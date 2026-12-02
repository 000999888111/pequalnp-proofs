import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129881__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | p :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p then some hs else
      match hs' with
      | h :: hs2 => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none
      | [] => none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons p hs1 =>
      dsimp only at hbr
      cases hp : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb p
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs1 with
        | nil => cases hbr
        | cons h hs2 =>
          dsimp only at hbr
          cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hint_sound ht hn ho4 nk sub hi
      · exact hint_sound ht hn ho4 nk sub hp
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def rdK (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r => rdK tab n r (get16D tab (Nat.add 585 (Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z)) :: acc)
      | _ => (acc.reverse, [])
def decH (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def decS (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def s1_T : Nat := 0x2c2c2c2c2c2c2c2c
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Y (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32]
def s1_QM : List Nat := [1,2,16,64,128]
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM (toC16 s1_t.cuts) (toC16 (s1_t.kws.map mkKwM)) := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a0,0x5050505050505050,0xeeeeeeeeeeeeeeee,0x2222222222222222,0xdcdcdcdcdcdcdcdc,0xe0e0e0e0e0e0e0e0]]
def s1_P1 : List (List Nat) := []
def s1_D1 : List (List Nat) := decS s1_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s1_I1 : LevelN true s1_T 1 s1_D1 := levelStep_fast (nl := 0) (nx := []) (decH s1_P1 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_X1 := toC16 s1_D1
set_option maxHeartbeats 0 in
theorem s1_N1 : 2 = s1_D1.length := by decide +kernel
def s1_P2 : List (List Nat) := [[0,1]]
def s1_D2 : List (List Nat) := decS s1_W 4 [0x1063150310431033]
set_option maxHeartbeats 0 in
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := levelStep_fast (nl := 2) (nx := s1_X1) (decH s1_P2 2 [16]) s1_cfg s1_I1 s1_N1 rfl (by decide +kernel)
def s1_X2 := toC16 s1_D2
set_option maxHeartbeats 0 in
theorem s1_N2 : 4 = s1_D2.length := by decide +kernel
def s1_P3 : List (List Nat) := [[2,3,0,1]]
def s1_D3 : List (List Nat) := decS s1_W 1 [4131]
set_option maxHeartbeats 0 in
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep_fast (nl := 4) (nx := s1_X2) (decH s1_P3 4 [12816]) s1_cfg s1_I2 s1_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_I3 (by decide +kernel)
def s2_T : Nat := 0x1e1e1e1e1e1e1e1e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Y (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16]
def s2_QM : List Nat := [1,32,64,128]
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM (toC16 s2_t.cuts) (toC16 (s2_t.kws.map mkKwM)) := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xeeeeeeeeeeeeeeee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x2222222222222222,0x4444444444444444]]
def s2_P1 : List (List Nat) := []
def s2_D1 : List (List Nat) := decS s2_W 1 [18]
set_option maxHeartbeats 0 in
theorem s2_I1 : LevelN true s2_T 1 s2_D1 := levelStep_fast (nl := 0) (nx := []) (decH s2_P1 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_X1 := toC16 s2_D1
set_option maxHeartbeats 0 in
theorem s2_N1 : 1 = s2_D1.length := by decide +kernel
def s2_P2 : List (List Nat) := [[0]]
def s2_D2 : List (List Nat) := decS s2_W 5 [0x3034301230133012,37]
set_option maxHeartbeats 0 in
theorem s2_I2 : LevelN true s2_T 2 s2_D2 := levelStep_fast (nl := 1) (nx := s2_X1) (decH s2_P2 1 [0]) s2_cfg s2_I1 s2_N1 rfl (by decide +kernel)
def s2_X2 := toC16 s2_D2
set_option maxHeartbeats 0 in
theorem s2_N2 : 5 = s2_D2.length := by decide +kernel
def s2_P3 : List (List Nat) := [[2,1,0,3,4]]
def s2_D3 : List (List Nat) := decS s2_W 1 [803]
set_option maxHeartbeats 0 in
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := levelStep_fast (nl := 5) (nx := s2_X2) (decH s2_P3 5 [274960]) s2_cfg s2_I2 s2_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_I3 (by decide +kernel)
def s3_T : Nat := 0x6e6e6e6e6e6e6e6e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Y (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32,64]
def s3_QM : List Nat := [1,16,128]
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM (toC16 s3_t.cuts) (toC16 (s3_t.kws.map mkKwM)) := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xc0c0c0c0c0c0c0c,0xc0c0c0c0c0c0c0c0,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0xc4c4c4c4c4c4c4c4,0xa2a2a2a2a2a2a2a2]]
def s3_P1 : List (List Nat) := []
def s3_D1 : List (List Nat) := decS s3_W 2 [1582850]
set_option maxHeartbeats 0 in
theorem s3_I1 : LevelN true s3_T 1 s3_D1 := levelStep_fast (nl := 0) (nx := []) (decH s3_P1 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_X1 := toC16 s3_D1
set_option maxHeartbeats 0 in
theorem s3_N1 : 2 = s3_D1.length := by decide +kernel
def s3_P2 : List (List Nat) := [[1,0]]
def s3_D2 : List (List Nat) := decS s3_W 4 [0x1063105314031033]
set_option maxHeartbeats 0 in
theorem s3_I2 : LevelN true s3_T 2 s3_D2 := levelStep_fast (nl := 2) (nx := s3_X1) (decH s3_P2 2 [16]) s3_cfg s3_I1 s3_N1 rfl (by decide +kernel)
def s3_X2 := toC16 s3_D2
set_option maxHeartbeats 0 in
theorem s3_N2 : 4 = s3_D2.length := by decide +kernel
def s3_P3 : List (List Nat) := [[2,3,1,0]]
def s3_D3 : List (List Nat) := decS s3_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s3_I3 : LevelN true s3_T 3 s3_D3 := levelStep_fast (nl := 4) (nx := s3_X2) (decH s3_P3 4 [12816]) s3_cfg s3_I2 s3_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_I3 (by decide +kernel)
def s4_T : Nat := 0xacacacacacacacac
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Y (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM (toC16 s4_t.cuts) (toC16 (s4_t.kws.map mkKwM)) := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P2 : List (List Nat) := []
def s4_D2 : List (List Nat) := decS s4_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s4_I2 : LevelN true s4_T 2 s4_D2 := levelStep_fast (nl := 0) (nx := []) (decH s4_P2 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_I2 (by decide +kernel)
def s5_T : Nat := 0x7ac07ac07ac07ac
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[1,3,0],false),(0xcccccccccccccccc,3,[3,2,0],true),(0xff00ff00ff00ff,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s5_y0 : SliceProp true s5_R s5_T (0x3333333333333333,4,[0,3,2],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y1 : SliceProp true s5_R s5_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y2 : SliceProp true s5_R s5_T (0xf0f0f0f0f0f0f0f,4,[1,3,0],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y3 : SliceProp true s5_R s5_T (0xcccccccccccccccc,3,[3,2,0],true) := mkSlice (w := 2) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y4 : SliceProp true s5_R s5_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
theorem s5_Y : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_y0,s5_y1,s5_y2,s5_y3,s5_y4,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(0,[]),(2,[]),(1,[]),(1,[(1,0,1)]),(2,[(0,1,2)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(1,[(2,0,1)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Y (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128,256,512,1024]
def s5_QM : List Nat := [1,2,16,64,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 11 11 511 7 9 512 0x40201008040201 0x7fffffffffffffff s5_PM s5_QM (toC16 s5_t.cuts) (toC16 (s5_t.kws.map mkKwM)) := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfcfcfcfcfcfcfcfc,0xaa00aa00aa00aa,0xa8a8a8a8a8a8a8a8,0xfff0fff0fff0fff0,0xaa00aa00aa00aa00,0xc0c0c0c0c0c0c0c,0xffccffccffccffcc,0xfc00fc00fc00fc,0xaaa0aaa0aaa0aaa0,0x3300330033003300,0xa0a0a0a0a0a0a0a,0xf000f000f000f00],[0xfaf0faf0faf0faf0,0x88aa88aa88aa88aa,0xf0faf0faf0faf0fa,0x2222222222222222,0xa000a000a000a,0x5454545454545454,0xfc00fc00fc00fc00,0xff0aff0aff0aff0a,0xf3f0f3f0f3f0f3f0,0x5550555055505550,0xf2f2f2f2f2f2f2f2,0xaa88aa88aa88aa88,0xa0aaa0aaa0aaa0aa,0xff22ff22ff22ff22,0xf0c0f0c0f0c0f0c,0xf8f8f8f8f8f8f8f8]]
def s5_P3 : List (List Nat) := [[5]]
def s5_D3 : List (List Nat) := decS s5_W 4 [0x9924106294147924,0x146a6414]
set_option maxHeartbeats 0 in
theorem s5_I3 : LevelN true s5_T 3 s5_D3 := levelStep_fast (nl := 0) (nx := []) (decH s5_P3 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_X3 := toC16 s5_D3
set_option maxHeartbeats 0 in
theorem s5_N3 : 4 = s5_D3.length := by decide +kernel
def s5_P4 : List (List Nat) := [[0,5,6,8,2,7,11,13,4,12,9,1,14]]
def s5_D4x0 : List (List Nat) := decS s5_W 32 [0x2295140255140285,0x323951032b95103,0x364140c941032651,0x5103394179032510,0x325570328514d902,0xe910325103595570,0x2571030a51f90325,0x22a5140229511a03,0x323a51032895103,0x5710339519903251,0x8941903255190328,0x324955140265103,0x8095102095514064,258]
set_option maxHeartbeats 0 in
theorem s5_I4x0 : LevelN true s5_T 4 s5_D4x0 := levelStep_fast (nl := 4) (nx := s5_X3) (decH s5_P4 40 [0x3013019101201726,0x7094024029806230,0x903391505058]) s5_cfg s5_I3 s5_N3 rfl (by decide +kernel)
def s5_D4x1 : List (List Nat) := decS s5_W 3 [0xa503269554a10325,66341]
set_option maxHeartbeats 0 in
theorem s5_I4x1 : LevelN true s5_T 4 s5_D4x1 := levelStep_fast (nl := 4) (nx := s5_X3) (decH s5_P4 2 [4]) s5_cfg s5_I3 s5_N3 rfl (by decide +kernel)
def s5_D4 : List (List Nat) := (s5_D4x0 ++ s5_D4x1)
theorem s5_I4 : LevelN true s5_T 4 s5_D4 := (LevelN_append s5_I4x0 s5_I4x1)
def s5_X4 := toC16 s5_D4
set_option maxHeartbeats 0 in
theorem s5_N4 : 35 = s5_D4.length := by decide +kernel
def s5_P5 : List (List Nat) := [[0,2,3,1,4,5,14,7,42,41,22,23,11,12,6,35],[24,36,39,44,10,28,43,15,34,20,27,38,40,17,21,29],[16,18,13,19,33,30,45,31,37,26,25,32]]
def s5_D5 : List (List Nat) := decS s5_W 11 [0x3251032a95102094,0x8514032514024710,0x9103251032551032,0x5103259510324951,1061481]
set_option maxHeartbeats 0 in
theorem s5_I5 : LevelN true s5_T 5 s5_D5 := levelStep_fast (nl := 35) (nx := s5_X4) (decH s5_P5 162 [0x2c9010209b982121,0xe929191010103d90,0x232010121a640af9,0x249394a5053a2a25,0x8a07a51016a05a21,0x39a0310101010405,0x393459359aa31034,0x94746ba270719698,0x1a92999890949437,0x1da020104ca89690,0x9931020bfaea040,0x794261b341012101,0x232a93231032b432]) s5_cfg s5_I4 s5_N4 rfl (by decide +kernel)
def s5_X5 := toC16 s5_D5
set_option maxHeartbeats 0 in
theorem s5_N5 : 11 = s5_D5.length := by decide +kernel
def s5_P6 : List (List Nat) := [[2,3,4,12,20,16,17,15,14,11,18,19,13,21]]
def s5_D6 : List (List Nat) := decS s5_W 1 [66340]
set_option maxHeartbeats 0 in
theorem s5_I6 : LevelN true s5_T 6 s5_D6 := levelStep_fast (nl := 11) (nx := s5_X5) (decH s5_P6 19 [0x9010987065421320,0x49391291]) s5_cfg s5_I5 s5_N5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_I6 (by decide +kernel)
def s6_T : Nat := 0x6a6a6a6a6a6a6a6a
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Y (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,64]
def s6_QM : List Nat := [1,4,16,128]
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM (toC16 s6_t.cuts) (toC16 (s6_t.kws.map mkKwM)) := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xc0c0c0c0c0c0c0c,0x3030303030303030]]
def s6_P1 : List (List Nat) := []
def s6_D1 : List (List Nat) := decS s6_W 1 [258]
set_option maxHeartbeats 0 in
theorem s6_I1 : LevelN true s6_T 1 s6_D1 := levelStep_fast (nl := 0) (nx := []) (decH s6_P1 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_X1 := toC16 s6_D1
set_option maxHeartbeats 0 in
theorem s6_N1 : 1 = s6_D1.length := by decide +kernel
def s6_P2 : List (List Nat) := [[0]]
def s6_D2 : List (List Nat) := decS s6_W 5 [0x3102305320433103,528]
set_option maxHeartbeats 0 in
theorem s6_I2 : LevelN true s6_T 2 s6_D2 := levelStep_fast (nl := 1) (nx := s6_X1) (decH s6_P2 1 [0]) s6_cfg s6_I1 s6_N1 rfl (by decide +kernel)
def s6_X2 := toC16 s6_D2
set_option maxHeartbeats 0 in
theorem s6_N2 : 5 = s6_D2.length := by decide +kernel
def s6_P3 : List (List Nat) := [[4,0,3,1,2]]
def s6_D3 : List (List Nat) := decS s6_W 1 [12803]
set_option maxHeartbeats 0 in
theorem s6_I3 : LevelN true s6_T 3 s6_D3 := levelStep_fast (nl := 5) (nx := s6_X2) (decH s6_P3 5 [274960]) s6_cfg s6_I2 s6_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_I3 (by decide +kernel)
def s7_T : Nat := 0x606060606060606
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Y (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4]
def s7_QM : List Nat := [1,8,16,32,64,128]
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 63 2 6 64 65 4095 s7_PM s7_QM (toC16 s7_t.cuts) (toC16 (s7_t.kws.map mkKwM)) := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c]]
def s7_P1 : List (List Nat) := []
def s7_D1 : List (List Nat) := decS s7_W 2 [5514802]
set_option maxHeartbeats 0 in
theorem s7_I1 : LevelN true s7_T 1 s7_D1 := levelStep_fast (nl := 0) (nx := []) (decH s7_P1 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_X1 := toC16 s7_D1
set_option maxHeartbeats 0 in
theorem s7_N1 : 2 = s7_D1.length := by decide +kernel
def s7_P2 : List (List Nat) := [[1,0]]
def s7_D2 : List (List Nat) := decS s7_W 4 [0x163501340230233]
set_option maxHeartbeats 0 in
theorem s7_I2 : LevelN true s7_T 2 s7_D2 := levelStep_fast (nl := 2) (nx := s7_X1) (decH s7_P2 3 [1]) s7_cfg s7_I1 s7_N1 rfl (by decide +kernel)
def s7_X2 := toC16 s7_D2
set_option maxHeartbeats 0 in
theorem s7_N2 : 4 = s7_D2.length := by decide +kernel
def s7_P3 : List (List Nat) := [[1,0,2,3]]
def s7_D3 : List (List Nat) := decS s7_W 1 [531]
set_option maxHeartbeats 0 in
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := levelStep_fast (nl := 4) (nx := s7_X2) (decH s7_P3 4 [12816]) s7_cfg s7_I2 s7_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_I3 (by decide +kernel)
def s8_T : Nat := 0x6fa06fa06fa06fa
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s8_y0 : SliceProp true s8_R s8_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_y1 : SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_y2 : SliceProp true s8_R s8_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s8_B s7_B s7_L (by decide +kernel)
theorem s8_Y : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_y0,s8_y1,s8_y2,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Y (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,32,64,128,512,1024]
def s8_QM : List Nat := [1,4,256,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff s8_PM s8_QM (toC16 s8_t.cuts) (toC16 (s8_t.kws.map mkKwM)) := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s8_P5 : List (List Nat) := [[1,2,0]]
def s8_D5 : List (List Nat) := decS s8_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s8_I5 : LevelN true s8_T 5 s8_D5 := levelStep_fast (nl := 0) (nx := []) (decH s8_P5 5 [65794]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_I5 (by decide +kernel)
def s9_T : Nat := 0x2cf02cf02cf02cf0
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[2,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s9_y0 : SliceProp true s9_R s9_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_y1 : SliceProp true s9_R s9_T (0xaaaaaaaaaaaaaaaa,4,[2,1,3],false) := mkSlice (w := 1) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_y2 : SliceProp true s9_R s9_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s9_B s1_B s1_L (by decide +kernel)
theorem s9_Y : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_y0,s9_y1,s9_y2,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(1,0,1)]),(0,[(1,0,1),(0,3,2)]),(0,[(2,0,1)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Y (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,32,64,128,1024,2048,8192]
def s9_QM : List Nat := [1,2,4,8,256,512,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff s9_PM s9_QM (toC16 s9_t.cuts) (toC16 (s9_t.kws.map mkKwM)) := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0c0c0c0c,0xfcfcfcfcfcfcfcfc,0x3030303030303030,0xfc00fc00fc00fc00]]
def s9_P3 : List (List Nat) := [[4]]
def s9_D3 : List (List Nat) := decS s9_W 1 [532740]
set_option maxHeartbeats 0 in
theorem s9_I3 : LevelN true s9_T 3 s9_D3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P3 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_X3 := toC16 s9_D3
set_option maxHeartbeats 0 in
theorem s9_N3 : 1 = s9_D3.length := by decide +kernel
def s9_P4 : List (List Nat) := [[0,1,5,3,6,2]]
def s9_D4 : List (List Nat) := decS s9_W 4 [0x2105321055321405,0x32107536]
set_option maxHeartbeats 0 in
theorem s9_I4 : LevelN true s9_T 4 s9_D4 := levelStep_fast (nl := 1) (nx := s9_X3) (decH s9_P4 10 [0x154032010]) s9_cfg s9_I3 s9_N3 rfl (by decide +kernel)
def s9_X4 := toC16 s9_D4
set_option maxHeartbeats 0 in
theorem s9_N4 : 4 = s9_D4.length := by decide +kernel
def s9_P5 : List (List Nat) := [[0,1,2,6,8,7,9]]
def s9_D5 : List (List Nat) := decS s9_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s9_I5 : LevelN true s9_T 5 s9_D5 := levelStep_fast (nl := 4) (nx := s9_X4) (decH s9_P5 8 [0x65432010]) s9_cfg s9_I4 s9_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_I5 (by decide +kernel)
def s10_T : Nat := 0x3e3e3e3e3e3e3e3e
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Y (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32]
def s10_QM : List Nat := [1,64,128]
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 5 3 8 4681 32767 s10_PM s10_QM (toC16 s10_t.cuts) (toC16 (s10_t.kws.map mkKwM)) := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xeeeeeeeeeeeeeeee,0x2222222222222222,0xcececececececece,0xf2f2f2f2f2f2f2f2]]
def s10_P1 : List (List Nat) := []
def s10_D1 : List (List Nat) := decS s10_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s10_I1 : LevelN true s10_T 1 s10_D1 := levelStep_fast (nl := 0) (nx := []) (decH s10_P1 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_X1 := toC16 s10_D1
set_option maxHeartbeats 0 in
theorem s10_N1 : 2 = s10_D1.length := by decide +kernel
def s10_P2 : List (List Nat) := [[0,1]]
def s10_D2 : List (List Nat) := decS s10_W 4 [0x1063150341031033]
set_option maxHeartbeats 0 in
theorem s10_I2 : LevelN true s10_T 2 s10_D2 := levelStep_fast (nl := 2) (nx := s10_X1) (decH s10_P2 2 [16]) s10_cfg s10_I1 s10_N1 rfl (by decide +kernel)
def s10_X2 := toC16 s10_D2
set_option maxHeartbeats 0 in
theorem s10_N2 : 4 = s10_D2.length := by decide +kernel
def s10_P3 : List (List Nat) := [[2,3,1,0]]
def s10_D3 : List (List Nat) := decS s10_W 1 [4131]
set_option maxHeartbeats 0 in
theorem s10_I3 : LevelN true s10_T 3 s10_D3 := levelStep_fast (nl := 4) (nx := s10_X2) (decH s10_P3 4 [12816]) s10_cfg s10_I2 s10_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_I3 (by decide +kernel)
def s11_T : Nat := 0x2e2e2e2e2e2e2e2e
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Y (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32]
def s11_QM : List Nat := [1,16,64,128]
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM (toC16 s11_t.cuts) (toC16 (s11_t.kws.map mkKwM)) := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s11_P2 : List (List Nat) := []
def s11_D2 : List (List Nat) := decS s11_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s11_I2 : LevelN true s11_T 2 s11_D2 := levelStep_fast (nl := 0) (nx := []) (decH s11_P2 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_I2 (by decide +kernel)
def s12_T : Nat := 0x676067606760676
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xff00ff00ff00ff,4,[2,0,1],false),(0x5555555555555555,3,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s12_y0 : SliceProp true s12_R s12_T (0xff00ff00ff00ff,4,[2,0,1],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y1 : SliceProp true s12_R s12_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y2 : SliceProp true s12_R s12_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y3 : SliceProp true s12_R s12_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s12_B s7_B s7_L (by decide +kernel)
theorem s12_Y : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_y0,s12_y1,s12_y2,s12_y3,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(2,[]),(0,[(1,0,1)]),(0,[]),(0,[(2,0,1),(1,3,2)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2),(1,3,1)]),(0,[(2,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Y (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,16,32,64,512,1024]
def s12_QM : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 10 10 511 7 9 512 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM (toC16 s12_t.cuts) (toC16 (s12_t.kws.map mkKwM)) := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xeeeeeeeeeeeeeeee,0x5050505050505050,0xfcfcfcfcfcfcfcfc,0x3030303030303030,0xfafafafafafafafa,0xdcdcdcdcdcdcdcdc,0xbabababababababa]]
def s12_P3 : List (List Nat) := [[5,8]]
def s12_D3 : List (List Nat) := decS s12_W 2 [0x103194100924]
set_option maxHeartbeats 0 in
theorem s12_I3 : LevelN true s12_T 3 s12_D3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P3 2 [16]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_X3 := toC16 s12_D3
set_option maxHeartbeats 0 in
theorem s12_N3 : 2 = s12_D3.length := by decide +kernel
def s12_P4 : List (List Nat) := [[0,1,10,2,6,7,11,9,3]]
def s12_D4 : List (List Nat) := decS s12_W 5 [0x325103255104325,0x18032510327516]
set_option maxHeartbeats 0 in
theorem s12_I4 : LevelN true s12_T 4 s12_D4 := levelStep_fast (nl := 2) (nx := s12_X3) (decH s12_P4 11 [0x18706154320]) s12_cfg s12_I3 s12_N3 rfl (by decide +kernel)
def s12_X4 := toC16 s12_D4
set_option maxHeartbeats 0 in
theorem s12_N4 : 5 = s12_D4.length := by decide +kernel
def s12_P5 : List (List Nat) := [[1,0,2,10,14,11,12,13,4]]
def s12_D5 : List (List Nat) := decS s12_W 1 [66340]
set_option maxHeartbeats 0 in
theorem s12_I5 : LevelN true s12_T 5 s12_D5 := levelStep_fast (nl := 5) (nx := s12_X4) (decH s12_P5 13 [0x807620541231]) s12_cfg s12_I4 s12_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_I5 (by decide +kernel)
def s13_T : Nat := 0xefa0efa0efa0efa
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s13_y0 : SliceProp true s13_R s13_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
theorem s13_Y : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_y0,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Y (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s13_QM : List Nat := [1,4,256,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff s13_PM s13_QM (toC16 s13_t.cuts) (toC16 (s13_t.kws.map mkKwM)) := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s13_P4 : List (List Nat) := [[0]]
def s13_D4 : List (List Nat) := decS s13_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s13_I4 : LevelN true s13_T 4 s13_D4 := levelStep_fast (nl := 0) (nx := []) (decH s13_P4 1 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_I4 (by decide +kernel)
def s14_T : Nat := 0x2cec2cec2cec2cec
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s14_y0 : SliceProp true s14_R s14_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s14_B s3_B s3_L (by decide +kernel)
theorem s14_Y : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_y0,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Y (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s14_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s14_PM s14_QM (toC16 s14_t.cuts) (toC16 (s14_t.kws.map mkKwM)) := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P4 : List (List Nat) := [[0]]
def s14_D4 : List (List Nat) := decS s14_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := levelStep_fast (nl := 0) (nx := []) (decH s14_P4 1 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_I4 (by decide +kernel)
def s15_T : Nat := 0xa8cca8cca8cca8cc
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := []
theorem s15_Y : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Y (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s15_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s15_PM s15_QM (toC16 s15_t.cuts) (toC16 (s15_t.kws.map mkKwM)) := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P3 : List (List Nat) := []
def s15_D3 : List (List Nat) := decS s15_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s15_I3 : LevelN true s15_T 3 s15_D3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_I3 (by decide +kernel)
def s16_T : Nat := 0xaac0aac0aac0aac0
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s16_y0 : SliceProp true s16_R s16_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s16_B s4_B s4_L (by decide +kernel)
theorem s16_Y : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_y0,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Y (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,128,512,2048,8192,32768]
def s16_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s16_PM s16_QM (toC16 s16_t.cuts) (toC16 (s16_t.kws.map mkKwM)) := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P3 : List (List Nat) := [[0]]
def s16_D3 : List (List Nat) := decS s16_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s16_I3 : LevelN true s16_T 3 s16_D3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P3 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_I3 (by decide +kernel)
def s17_T : Nat := 0x2eee2eee2eee2eee
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s17_y0 : SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s17_B s11_B s11_L (by decide +kernel)
theorem s17_Y : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_y0,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Y (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s17_QM : List Nat := [1,16,256,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s17_PM s17_QM (toC16 s17_t.cuts) (toC16 (s17_t.kws.map mkKwM)) := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s17_P3 : List (List Nat) := [[0]]
def s17_D3 : List (List Nat) := decS s17_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s17_I3 : LevelN true s17_T 3 s17_D3 := levelStep_fast (nl := 0) (nx := []) (decH s17_P3 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_I3 (by decide +kernel)
def s18_T : Nat := 0x676fa720676fa72
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,2,18)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xcccccccccccccccc,7,[3,2,0,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xf000f000f000f,4,[4,0,1],false),(0xf0f0f0f0f0f0f0f,6,[3,4,0,1],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xff00ff00ff00ff,5,[2,4,0,1],false),(0xff000000ff0000,4,[2,0,1],false),(0x5555555555555555,5,[1,2,4,3],false),(0xaaaaaaaaaaaaaaaa,4,[4,1,2,3],true),(0xf0f0f0f0f0f0f0f0,4,[4,0,1,3],true),(0xff000000ff,3,[2,0,1],false),(0x5555000055550000,3,[1,2,3],false),(0xf000f000f000f00,4,[0,1,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xa0a0a0a0a0a0a0a0,3,[4,1,3],true),(0xff000000ff000000,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s18_y0 : SliceProp true s18_R s18_T (0xcccccccccccccccc,7,[3,2,0,4],false) := mkSlice (w := 2) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y1 : SliceProp true s18_R s18_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y2 : SliceProp true s18_R s18_T (0xf000f000f000f,4,[4,0,1],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y3 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,6,[3,4,0,1],false) := mkSlice (w := 0) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y4 : SliceProp true s18_R s18_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y5 : SliceProp true s18_R s18_T (0xff00ff00ff00ff,5,[2,4,0,1],false) := mkSlice (w := 0) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y6 : SliceProp true s18_R s18_T (0xff000000ff0000,4,[2,0,1],false) := mkSlice (w := 16) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y7 : SliceProp true s18_R s18_T (0x5555555555555555,5,[1,2,4,3],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y8 : SliceProp true s18_R s18_T (0xaaaaaaaaaaaaaaaa,4,[4,1,2,3],true) := mkSlice (w := 1) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y9 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f0,4,[4,0,1,3],true) := mkSlice (w := 4) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y10 : SliceProp true s18_R s18_T (0xff000000ff,3,[2,0,1],false) := mkSlice (w := 0) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y11 : SliceProp true s18_R s18_T (0x5555000055550000,3,[1,2,3],false) := mkSlice (w := 16) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y12 : SliceProp true s18_R s18_T (0xf000f000f000f00,4,[0,1,4],false) := mkSlice (w := 8) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y13 : SliceProp true s18_R s18_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y14 : SliceProp true s18_R s18_T (0xa0a0a0a0a0a0a0a0,3,[4,1,3],true) := mkSlice (w := 5) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y15 : SliceProp true s18_R s18_T (0xff000000ff000000,4,[0,1,2],false) := mkSlice (w := 24) s18_B s7_B s7_L (by decide +kernel)
theorem s18_Y : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨s18_y0,s18_y1,s18_y2,s18_y3,s18_y4,s18_y5,s18_y6,s18_y7,s18_y8,s18_y9,s18_y10,s18_y11,s18_y12,s18_y13,s18_y14,s18_y15,by simp⟩
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(1,[]),(8,[]),(4,[]),(7,[]),(2,[]),(3,[]),(10,[]),(6,[]),(14,[]),(12,[]),(1,[(1,0,2)]),(5,[]),(0,[(1,1,2),(0,4,0)]),(13,[]),(0,[(3,1,3),(3,4,0)]),(11,[]),(0,[]),(2,[(2,0,1)]),(5,[(1,0,2)]),(3,[(1,1,2),(0,4,3)]),(0,[(3,2,3),(1,4,1)]),(0,[(3,2,3)]),(1,[(3,0,3)]),(0,[(0,0,3),(3,2,3)]),(1,[(0,0,3)]),(0,[(2,0,1)]),(15,[]),(2,[(1,0,1),(0,3,2)]),(2,[(1,0,1)]),(0,[(3,1,3)]),(0,[(3,1,3),(1,4,0)]),(0,[(0,0,3)]),(4,[(1,0,2),(2,4,3)]),(0,[(1,1,2)]),(6,[(1,0,1)]),(0,[(1,1,2),(2,0,1)]),(0,[(1,1,2),(3,1,3),(3,5,0)]),(0,[(3,1,3),(3,4,0),(2,1,2)]),(0,[(1,1,2),(3,1,3)]),(1,[(1,0,2),(3,2,3)]),(0,[(1,1,2),(3,0,4)]),(3,[(3,0,2)]),(0,[(0,2,3),(1,4,1)]),(0,[(1,1,2),(0,4,3)]),(4,[(1,0,2)]),(0,[(3,1,3),(2,4,2)]),(0,[(3,1,2)]),(0,[(3,1,2),(3,4,3)]),(1,[(2,0,2)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,2,3)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,4,5,6,9,11,12,13,14,15,17,18,20,21,22,25,26],[0,2,3,7,8,10,16,19,23,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Y (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,16,32,64,512,2048,4096,8192,16384,32768,131072,262144,1048576,2097152,4194304,33554432,67108864]
def s18_QM : List Nat := [1,4,8,128,256,1024,65536,524288,8388608,16777216,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 53 53 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s18_PM s18_QM (toC16 s18_t.cuts) (toC16 (s18_t.kws.map mkKwM)) := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xfafafafafafafafa,0xf0f00000f0f0000,0xf000ff00f000ff00,0xfafa0000fafa0000,0xf000f000f000f00,0xff000000ff000000,0x5555000055550000,0xfa00fa00fa00fa,0xfa00fa00fa00fa00,0xaa00aa00aa00aa00,0xa0a0a0a0a0a0a0a],[0xaaaa0000aaaa0000,0x5500550055005500,0xafafaaaaafafaaaa,0xff0fff00ff0fff00,0x505000005050000,0xf5f50000f5f50000,0xfafaf0f0fafaf0f0,0xf5f5f0f0f5f5f0f0,0x8c8c88888c8c8888]]
def s18_P5 : List (List Nat) := [[19,0,37,38,14,20,28]]
def s18_D5 : List (List Nat) := decS s18_W 3 [0x3962430f95257105,164624]
set_option maxHeartbeats 0 in
theorem s18_I5 : LevelN true s18_T 5 s18_D5 := levelStep_fast (nl := 0) (nx := []) (decH s18_P5 9 [0x654101302]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
def s18_X5 := toC16 s18_D5
set_option maxHeartbeats 0 in
theorem s18_N5 : 3 = s18_D5.length := by decide +kernel
def s18_P6 : List (List Nat) := [[0,7,5,2,18,1,3,9,42,8,4,13,35,16,15,11],[53,29,12,41,55,36,6,39,24,14,54,17,31,33,46,40],[48,43,44,21]]
def s18_D6 : List (List Nat) := decS s18_W 16 [0x6624319906237105,0x66253103962a9310,0x3106249310523710,0x9624310b962549,0x9310624510662451,0x1029624d9310624c,0x9310624831064193,0x2458310724e]
set_option maxHeartbeats 0 in
theorem s18_I6 : LevelN true s18_T 6 s18_D6 := levelStep_fast (nl := 3) (nx := s18_X5) (decH s18_P6 197 [0xa310325920979259,0x35313038932a31a0,0x1721713a71893631,0x808a96999069808,0x5159704ab9080a98,0x2292092291717171,0x5020202292020229,0x199151015a300901,0xd9c9391939c91939,0x7920090e91906939,0x17a11920906a2e9,0x1050108a0191016,0x49449454494f9606,0x19a1316314f94494,0x5010aa3043010160,0xb9160d9404010]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_X6 := toC16 s18_D6
set_option maxHeartbeats 0 in
theorem s18_N6 : 16 = s18_D6.length := by decide +kernel
def s18_P7 : List (List Nat) := [[5,4,8,10,6,3,2,27,9,11,1,49,60,30,22,23],[47,34,45,61,62,32,65,16,52,25,51,50,59,58,56,68],[66,26,54,55,57,53,67,63,64]]
def s18_D7 : List (List Nat) := decS s18_W 9 [0x6245310624310596,0x624310662431009,0x9624310296241931,0x9624310796243106,2371848]
set_option maxHeartbeats 0 in
theorem s18_I7 : LevelN true s18_T 7 s18_D7 := levelStep_fast (nl := 16) (nx := s18_X6) (decH s18_P7 193 [0x4892020101202a10,0x9414896991009041,0xa0195a094a3a0b9a,0x23090090396997a6,0x232a938a23232323,0xa3085491399a8183,0x4b98349caba0319a,0x7070c95053495830,0x94659707c97070d9,0x91526924e9396dae,0x9259515269261615,0x10129141791d9526,0x479412914179ea15,0xa14fa1f91290290,0x90520a2f91515121,0x2021901a201a01]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_X7 := toC16 s18_D7
set_option maxHeartbeats 0 in
theorem s18_N7 : 9 = s18_D7.length := by decide +kernel
def s18_P8 : List (List Nat) := [[6,1,17,3,54,59,53,61,60,58,55,56,57]]
def s18_D8 : List (List Nat) := decS s18_W 1 [2371845]
set_option maxHeartbeats 0 in
theorem s18_I8 : LevelN true s18_T 8 s18_D8 := levelStep_fast (nl := 9) (nx := s18_X7) (decH s18_P8 19 [0x1910209387165402,20523312]) s18_cfg s18_I7 s18_N7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_I8 (by decide +kernel)
def s19_T : Nat := 0x2ef02ef02ef02ef0
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[2,3,1],false),(0x3333333333333333,3,[0,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s19_y0 : SliceProp true s19_R s19_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y1 : SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,4,[2,3,1],false) := mkSlice (w := 1) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y2 : SliceProp true s19_R s19_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y3 : SliceProp true s19_R s19_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s19_B s11_B s11_L (by decide +kernel)
theorem s19_Y : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_y0,s19_y1,s19_y2,s19_y3,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[]),(0,[(3,0,2)]),(1,[(2,1,2)]),(0,[(3,0,2),(1,3,1)]),(1,[(2,1,2),(3,3,0)]),(0,[(1,0,1)]),(1,[(2,0,2)]),(0,[(0,0,2)]),(1,[(0,1,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Y (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,32,64,128,512,1024,2048,8192]
def s19_QM : List Nat := [1,2,4,8,256,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 12 12 255 8 8 256 0x101010101010101 0xffffffffffffffff s19_PM s19_QM (toC16 s19_t.cuts) (toC16 (s19_t.kws.map mkKwM)) := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x3300330033003300,0xf3f0f3f0f3f0f3f0,0xc0f0c0f0c0f0c0f0,0xf000f000f000f000,0xfcfcfcfcfcfcfcfc,0xcc00cc00cc00cc00,0x3030303030303030,0xf000f000f000f00]]
def s19_P3 : List (List Nat) := [[6,7]]
def s19_D3 : List (List Nat) := decS s19_W 4 [0x4152041604415044,4704]
set_option maxHeartbeats 0 in
theorem s19_I3 : LevelN true s19_T 3 s19_D3 := levelStep_fast (nl := 0) (nx := []) (decH s19_P3 4 [4112]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_X3 := toC16 s19_D3
set_option maxHeartbeats 0 in
theorem s19_N3 : 4 = s19_D3.length := by decide +kernel
def s19_P4 : List (List Nat) := [[4,1,5,12,13,0,8,14,15,10,11,9]]
def s19_D4 : List (List Nat) := decS s19_W 7 [0x8320513044137205,0x1951309041320451,0x13202951320]
set_option maxHeartbeats 0 in
theorem s19_I4 : LevelN true s19_T 4 s19_D4 := levelStep_fast (nl := 4) (nx := s19_X3) (decH s19_P4 17 [0x1909108726514320,10497]) s19_cfg s19_I3 s19_N3 rfl (by decide +kernel)
def s19_X4 := toC16 s19_D4
set_option maxHeartbeats 0 in
theorem s19_N4 : 7 = s19_D4.length := by decide +kernel
def s19_P5 : List (List Nat) := [[3,2,1,14,17,16,0,15,13,12,18]]
def s19_D5 : List (List Nat) := decS s19_W 1 [78340]
set_option maxHeartbeats 0 in
theorem s19_I5 : LevelN true s19_T 5 s19_D5 := levelStep_fast (nl := 7) (nx := s19_X4) (decH s19_P5 12 [0x19098765432010]) s19_cfg s19_I4 s19_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_I5 (by decide +kernel)
def s20_T : Nat := 0xacf0acf0acf0acf0
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s20_y0 : SliceProp true s20_R s20_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
theorem s20_Y : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨s20_y0,by simp⟩
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Y (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,32,64,128,1024,2048,8192,32768]
def s20_QM : List Nat := [1,2,4,8,256,512,4096,16384]
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s20_PM s20_QM (toC16 s20_t.cuts) (toC16 (s20_t.kws.map mkKwM)) := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s20_P4 : List (List Nat) := [[0]]
def s20_D4 : List (List Nat) := decS s20_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s20_I4 : LevelN true s20_T 4 s20_D4 := levelStep_fast (nl := 0) (nx := []) (decH s20_P4 1 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_I4 (by decide +kernel)
def s21_T : Nat := 0xbcbcbcbcbcbcbcbc
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := []
theorem s21_Y : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Y (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,16,32,128]
def s21_QM : List Nat := [1,2,64]
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 7 5 3 8 4681 32767 s21_PM s21_QM (toC16 s21_t.cuts) (toC16 (s21_t.kws.map mkKwM)) := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a0,0x5050505050505050,0x8888888888888888,0x4444444444444444,0x7070707070707070,0x4c4c4c4c4c4c4c4c]]
def s21_P1 : List (List Nat) := []
def s21_D1 : List (List Nat) := decS s21_W 2 [1581170]
set_option maxHeartbeats 0 in
theorem s21_I1 : LevelN true s21_T 1 s21_D1 := levelStep_fast (nl := 0) (nx := []) (decH s21_P1 0 []) s21_cfg (LevelN_nil true s21_T 0) rfl rfl (by decide +kernel)
def s21_X1 := toC16 s21_D1
set_option maxHeartbeats 0 in
theorem s21_N1 : 2 = s21_D1.length := by decide +kernel
def s21_P2 : List (List Nat) := [[1,0]]
def s21_D2 : List (List Nat) := decS s21_W 4 [0x1063105310431033]
set_option maxHeartbeats 0 in
theorem s21_I2 : LevelN true s21_T 2 s21_D2 := levelStep_fast (nl := 2) (nx := s21_X1) (decH s21_P2 2 [16]) s21_cfg s21_I1 s21_N1 rfl (by decide +kernel)
def s21_X2 := toC16 s21_D2
set_option maxHeartbeats 0 in
theorem s21_N2 : 4 = s21_D2.length := by decide +kernel
def s21_P3 : List (List Nat) := [[2,3,0,1]]
def s21_D3 : List (List Nat) := decS s21_W 1 [4131]
set_option maxHeartbeats 0 in
theorem s21_I3 : LevelN true s21_T 3 s21_D3 := levelStep_fast (nl := 4) (nx := s21_X2) (decH s21_P3 4 [12816]) s21_cfg s21_I2 s21_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_I3 (by decide +kernel)
def s22_T : Nat := 0x808a808a808a808a
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := []
theorem s22_Y : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Y (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,128,32768]
def s22_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s22_PM s22_QM (toC16 s22_t.cuts) (toC16 (s22_t.kws.map mkKwM)) := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s22_P3 : List (List Nat) := []
def s22_D3 : List (List Nat) := decS s22_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s22_I3 : LevelN true s22_T 3 s22_D3 := levelStep_fast (nl := 0) (nx := []) (decH s22_P3 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_I3 (by decide +kernel)
def s23_T : Nat := 0x2ef0ff002ef0ff00
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,24,25),(1,24,26),(2,16,20),(3,0,8),(4,4,20)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false),(0x5555555555555555,6,[1,2,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xa0a0a0a0a0a0a0a0,4,[3,4,1],false),(0x4444444444444444,4,[3,2,4],false),(0x1111111111111111,4,[2,3,4],false),(0x8888888888888888,4,[3,2,4],false),(0x3030303030303030,4,[0,3,4],false),(0xff00ff00ff00ff00,4,[4,2,1,0],true)]
set_option maxHeartbeats 0 in
theorem s23_y0 : SliceProp true s23_R s23_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y1 : SliceProp true s23_R s23_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y2 : SliceProp true s23_R s23_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y3 : SliceProp true s23_R s23_T (0xa0a0a0a0a0a0a0a0,4,[3,4,1],false) := mkSlice (w := 5) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y4 : SliceProp true s23_R s23_T (0x4444444444444444,4,[3,2,4],false) := mkSlice (w := 2) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y5 : SliceProp true s23_R s23_T (0x1111111111111111,4,[2,3,4],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y6 : SliceProp true s23_R s23_T (0x8888888888888888,4,[3,2,4],false) := mkSlice (w := 3) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y7 : SliceProp true s23_R s23_T (0x3030303030303030,4,[0,3,4],false) := mkSlice (w := 4) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y8 : SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[4,2,1,0],true) := mkSlice (w := 8) s23_B s22_B s22_L (by decide +kernel)
theorem s23_Y : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨s23_y0,s23_y1,s23_y2,s23_y3,s23_y4,s23_y5,s23_y6,s23_y7,s23_y8,by simp⟩
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(7,[]),(5,[]),(8,[]),(6,[]),(1,[]),(0,[(2,2,3)]),(0,[(0,2,3)]),(1,[(0,1,2)]),(0,[(3,1,3)]),(0,[(0,1,3)]),(0,[]),(0,[(0,1,3),(3,0,3)]),(0,[(3,0,3)]),(0,[(1,0,1)]),(2,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[8,9,10,11,12,13,14,15,20,21,22,23,25,26,27,29],[0,1,2,3,4,5,6,7,16,17,18,19,24,28,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Y (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [256,512,1024,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,33554432,67108864,0x8000000,0x20000000]
def s23_QM : List Nat := [1,2,4,8,16,32,64,128,65536,131072,262144,524288,16777216,0x10000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 17 17 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s23_PM s23_QM (toC16 s23_t.cuts) (toC16 (s23_t.kws.map mkKwM)) := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x5500550055005500,0xcc00cc00cc00cc00,0x3300330033003300,0xf000f000f000f000,0xf000f000f000f0,0xeeeeeeeeeeeeeeee]]
def s23_P5 : List (List Nat) := [[3,13,1]]
def s23_D5 : List (List Nat) := decS s23_W 2 [0x2108376210655]
set_option maxHeartbeats 0 in
theorem s23_I5 : LevelN true s23_T 5 s23_D5 := levelStep_fast (nl := 0) (nx := []) (decH s23_P5 6 [1056784]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
def s23_X5 := toC16 s23_D5
set_option maxHeartbeats 0 in
theorem s23_N5 : 2 = s23_D5.length := by decide +kernel
def s23_P6 : List (List Nat) := [[2,0,1,4,3,7,8,5,14,11,10,15,17,18,9]]
def s23_D6 : List (List Nat) := decS s23_W 6 [0x375210635210455,0x1019452104309621,0x21084362]
set_option maxHeartbeats 0 in
theorem s23_I6 : LevelN true s23_T 6 s23_D6 := levelStep_fast (nl := 2) (nx := s23_X5) (decH s23_P6 83 [0x9394818397181271,0x7219202090094240,0x3021311903049192,0x1350305301513020,0x2912924229242125,0x306036490615910,6]) s23_cfg s23_I5 s23_N5 rfl (by decide +kernel)
def s23_X6 := toC16 s23_D6
set_option maxHeartbeats 0 in
theorem s23_N6 : 6 = s23_D6.length := by decide +kernel
def s23_P7 : List (List Nat) := [[12,16,1,0,6,21,17,18,19,22,20]]
def s23_D7 : List (List Nat) := decS s23_W 1 [2163765]
set_option maxHeartbeats 0 in
theorem s23_I7 : LevelN true s23_T 7 s23_D7 := levelStep_fast (nl := 6) (nx := s23_X6) (decH s23_P7 18 [0x908212712310654,403]) s23_cfg s23_I6 s23_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_I7 (by decide +kernel)
def s24_T : Nat := 0x6fe06fe06fe06fe
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0x5555555555555555,3,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s24_y0 : SliceProp true s24_R s24_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s24_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_y1 : SliceProp true s24_R s24_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s24_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_y2 : SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_y3 : SliceProp true s24_R s24_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s24_B s7_B s7_L (by decide +kernel)
theorem s24_Y : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨s24_y0,s24_y1,s24_y2,s24_y3,by simp⟩
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Y (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s24_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff s24_PM s24_QM (toC16 s24_t.cuts) (toC16 (s24_t.kws.map mkKwM)) := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xeeeeeeeeeeeeeeee]]
def s24_P4 : List (List Nat) := [[0]]
def s24_D4 : List (List Nat) := decS s24_W 1 [3293445]
set_option maxHeartbeats 0 in
theorem s24_I4 : LevelN true s24_T 4 s24_D4 := levelStep_fast (nl := 0) (nx := []) (decH s24_P4 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_X4 := toC16 s24_D4
set_option maxHeartbeats 0 in
theorem s24_N4 : 1 = s24_D4.length := by decide +kernel
def s24_P5 : List (List Nat) := [[2,3,0,4,1]]
def s24_D5 : List (List Nat) := decS s24_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s24_I5 : LevelN true s24_T 5 s24_D5 := levelStep_fast (nl := 1) (nx := s24_X4) (decH s24_P5 7 [16843826]) s24_cfg s24_I4 s24_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_I5 (by decide +kernel)
def s25_T : Nat := 0xaffcaffcaffcaffc
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s25_y0 : SliceProp true s25_R s25_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s25_B s10_B s10_L (by decide +kernel)
theorem s25_Y : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨s25_y0,by simp⟩
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,13,15],[0,1,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Y (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,8192,32768]
def s25_QM : List Nat := [1,2,4096,16384]
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff s25_PM s25_QM (toC16 s25_t.cuts) (toC16 (s25_t.kws.map mkKwM)) := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s25_P4 : List (List Nat) := [[0]]
def s25_D4 : List (List Nat) := decS s25_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s25_I4 : LevelN true s25_T 4 s25_D4 := levelStep_fast (nl := 0) (nx := []) (decH s25_P4 1 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_I4 (by decide +kernel)
def s26_T : Nat := 0xa8eca8eca8eca8ec
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := []
theorem s26_Y : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Y (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s26_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff s26_PM s26_QM (toC16 s26_t.cuts) (toC16 (s26_t.kws.map mkKwM)) := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s26_P3 : List (List Nat) := []
def s26_D3 : List (List Nat) := decS s26_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s26_I3 : LevelN true s26_T 3 s26_D3 := levelStep_fast (nl := 0) (nx := []) (decH s26_P3 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_I3 (by decide +kernel)
def s27_T : Nat := 0x2ff02ff02ff02ff0
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,0,4),(3,0,8)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[2,3,1],false)]
set_option maxHeartbeats 0 in
theorem s27_y0 : SliceProp true s27_R s27_T (0xaaaaaaaaaaaaaaaa,4,[2,3,1],false) := mkSlice (w := 1) s27_B s3_B s3_L (by decide +kernel)
theorem s27_Y : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨s27_y0,by simp⟩
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[4,5,6,7,8,9,10,11,13],[0,1,2,3,12,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Y (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,32,64,128,256,512,1024,2048,8192]
def s27_QM : List Nat := [1,2,4,8,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff s27_PM s27_QM (toC16 s27_t.cuts) (toC16 (s27_t.kws.map mkKwM)) := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s27_P4 : List (List Nat) := [[0]]
def s27_D4 : List (List Nat) := decS s27_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s27_I4 : LevelN true s27_T 4 s27_D4 := levelStep_fast (nl := 0) (nx := []) (decH s27_P4 1 [0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_I4 (by decide +kernel)
def s28_T : Nat := 0x3cbfbc003cbfbc
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,7,23)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0x5555000055550000,4,[1,2,3],false),(0xffff0000ffff,5,[0,3,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[4,1,3,0],true),(0xcccccccccccccccc,4,[4,2,3,0],true),(0xff00ff00ff00ff,5,[0,4,1,2],false),(0xa0a0a0a0a0a0a0a,3,[1,3,4],false),(0x2222222222222222,3,[2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s28_y0 : SliceProp true s28_R s28_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y1 : SliceProp true s28_R s28_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y2 : SliceProp true s28_R s28_T (0x5555000055550000,4,[1,2,3],false) := mkSlice (w := 16) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y3 : SliceProp true s28_R s28_T (0xffff0000ffff,5,[0,3,1,2],false) := mkSlice (w := 0) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y4 : SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f0,4,[4,1,3,0],true) := mkSlice (w := 4) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y5 : SliceProp true s28_R s28_T (0xcccccccccccccccc,4,[4,2,3,0],true) := mkSlice (w := 2) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y6 : SliceProp true s28_R s28_T (0xff00ff00ff00ff,5,[0,4,1,2],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y7 : SliceProp true s28_R s28_T (0xa0a0a0a0a0a0a0a,3,[1,3,4],false) := mkSlice (w := 1) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y8 : SliceProp true s28_R s28_T (0x2222222222222222,3,[2,3,4],false) := mkSlice (w := 1) s28_B s11_B s11_L (by decide +kernel)
theorem s28_Y : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨s28_y0,s28_y1,s28_y2,s28_y3,s28_y4,s28_y5,s28_y6,s28_y7,s28_y8,by simp⟩
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(5,[]),(8,[]),(7,[]),(4,[]),(3,[]),(2,[]),(1,[]),(1,[(1,0,2),(1,1,2)]),(0,[]),(1,[(1,0,2)]),(3,[(1,1,3)]),(3,[(1,1,2)]),(2,[(1,0,2)]),(2,[(2,1,2)]),(1,[(2,1,2)]),(0,[(2,1,2)]),(2,[(1,1,2)]),(1,[(1,1,2)]),(0,[(1,1,2)]),(2,[(2,0,2)]),(0,[(2,0,2)]),(1,[(2,0,2)]),(0,[(0,0,1),(1,4,2)]),(0,[(1,0,2)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(0,0,1),(1,0,1)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(1,[(0,0,1),(1,4,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,4,5,7,8,9,10,11,12,13,15,18,19,20,21],[0,1,6,14,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Y (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,8,16,32,128,256,512,1024,2048,4096,8192,32768,262144,524288,1048576,2097152]
def s28_QM : List Nat := [1,2,64,16384,65536,131072,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 32 32 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s28_PM s28_QM (toC16 s28_t.cuts) (toC16 (s28_t.kws.map mkKwM)) := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xc0c0c0c0c0c0c0c0,0xfff0fff0fff0fff0,0xffccffccffccffcc,0xffc0ffc0ffc0ffc0,0xfcfcfcfcfcfcfcfc,0xcc00cc00cc00cc,0xc0c0c0c0c0c0c0c,0xf000f000f000f0,0x3030303030303030,0xfc00fc00fc00fc,0xff0cff0cff0cff0c],[0xff30ff30ff30ff30,0xffc00000ffc0,0xffc00000ffc00000]]
def s28_P4 : List (List Nat) := [[8]]
def s28_D4 : List (List Nat) := decS s28_W 4 [0x2051675058320895,0x14505958993]
set_option maxHeartbeats 0 in
theorem s28_I4 : LevelN true s28_T 4 s28_D4 := levelStep_fast (nl := 0) (nx := []) (decH s28_P4 1 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_X4 := toC16 s28_D4
set_option maxHeartbeats 0 in
theorem s28_N4 : 4 = s28_D4.length := by decide +kernel
def s28_P5 : List (List Nat) := [[3,1,23,33,31,8,2,6,35,0,11,12,7,5,27,34],[32,4,10]]
def s28_D5 : List (List Nat) := decS s28_W 11 [0x518432061673206,0x4250618320514095,0x293961432059616,0x4350616943206142,0x491961794320617,323]
set_option maxHeartbeats 0 in
theorem s28_I5 : LevelN true s28_T 5 s28_D5 := levelStep_fast (nl := 4) (nx := s28_X4) (decH s28_P5 38 [0x107493972919635,0x6924242428101059,0x1309990889309579,6]) s28_cfg s28_I4 s28_N4 rfl (by decide +kernel)
def s28_X5 := toC16 s28_D5
set_option maxHeartbeats 0 in
theorem s28_N5 : 11 = s28_D5.length := by decide +kernel
def s28_P6 : List (List Nat) := [[1,3,4,2,0,5,6,7,19,18,10,24,26,25,34,20],[21,42,38,14,16,36,32,17,11,28,40,13,12,37,22,39],[29,15,33,35,41,30]]
def s28_D6 : List (List Nat) := decS s28_W 8 [0x1432019614093206,0x1432039614320296,0x614325061643206,0x1432049617432]
set_option maxHeartbeats 0 in
theorem s28_I6 : LevelN true s28_T 6 s28_D6 := levelStep_fast (nl := 11) (nx := s28_X5) (decH s28_P6 175 [0x5920493904903920,0x34312306054a0420,0x94893793795a3569,0x32356346a2363736,0x95a914130199237a,0x2098a94991b98a1b,0x234d92c980928209,0x25f92f9424e92420,0x1310a13710a126e9,0x931a59135614aa9a,0x919029019291901c,0x42014d92a0401a2,0x6171062a053a03a4,0x101ca105614ba101,2192]) s28_cfg s28_I5 s28_N5 rfl (by decide +kernel)
def s28_X6 := toC16 s28_D6
set_option maxHeartbeats 0 in
theorem s28_N6 : 8 = s28_D6.length := by decide +kernel
def s28_P7 : List (List Nat) := [[5,9,6,7,0,37,32,34,39,38,33,36,35]]
def s28_D7 : List (List Nat) := decS s28_W 1 [1323525]
set_option maxHeartbeats 0 in
theorem s28_I7 : LevelN true s28_T 7 s28_D7 := levelStep_fast (nl := 8) (nx := s28_X6) (decH s28_P7 23 [0x2019094876513131,0x2020392940]) s28_cfg s28_I6 s28_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_I7 (by decide +kernel)
def s29_T : Nat := 0x3affcac03affcac
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,0,16)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0x5555555555555555,7,[3,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s29_y0 : SliceProp true s29_R s29_T (0x5555555555555555,7,[3,1,2,4],false) := mkSlice (w := 0) s29_B s5_B s5_L (by decide +kernel)
theorem s29_Y : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨s29_y0,by simp⟩
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,5,7,10,11,12,13,14,15,16,17,18,19,21,23,24,25],[0,1,4,6,8,9,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Y (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,32,128,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,16777216,33554432]
def s29_QM : List Nat := [1,2,16,64,256,512,1048576,4194304,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s29_PM s29_QM (toC16 s29_t.cuts) (toC16 (s29_t.kws.map mkKwM)) := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s29_P7 : List (List Nat) := [[0]]
def s29_D7 : List (List Nat) := decS s29_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s29_I7 : LevelN true s29_T 7 s29_D7 := levelStep_fast (nl := 0) (nx := []) (decH s29_P7 1 [0]) s29_cfg (LevelN_nil true s29_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_I7 (by decide +kernel)
def s30_T : Nat := 0x88b888b888b888b8
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
set_option maxHeartbeats 0 in
theorem s30_y0 : SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true) := mkSlice (w := 4) s30_B s11_B s11_L (by decide +kernel)
theorem s30_Y : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨s30_y0,by simp⟩
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Y (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,16,32,128,2048,32768]
def s30_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s30_PM s30_QM (toC16 s30_t.cuts) (toC16 (s30_t.kws.map mkKwM)) := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s30_P3 : List (List Nat) := [[0]]
def s30_D3 : List (List Nat) := decS s30_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s30_I3 : LevelN true s30_T 3 s30_D3 := levelStep_fast (nl := 0) (nx := []) (decH s30_P3 1 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_I3 (by decide +kernel)
def s31_T : Nat := 0x8880b8b08880b8b0
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,4,20)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false),(0xff00ff00ff00ff,4,[2,0,1,4],false),(0xffff0000ffff,4,[0,2,3,1],false),(0xf000f000f000f000,3,[4,1,0],true)]
set_option maxHeartbeats 0 in
theorem s31_y0 : SliceProp true s31_R s31_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false) := mkSlice (w := 1) s31_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_y1 : SliceProp true s31_R s31_T (0xff00ff00ff00ff,4,[2,0,1,4],false) := mkSlice (w := 0) s31_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_y2 : SliceProp true s31_R s31_T (0xffff0000ffff,4,[0,2,3,1],false) := mkSlice (w := 0) s31_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_y3 : SliceProp true s31_R s31_T (0xf000f000f000f000,3,[4,1,0],true) := mkSlice (w := 12) s31_B s11_B s11_L (by decide +kernel)
theorem s31_Y : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨s31_y0,s31_y1,s31_y2,s31_y3,by simp⟩
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[4,5,7,11,12,13,15,23,27,31],[0,1,2,3,6,8,9,10,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Y (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [16,32,128,2048,4096,8192,32768,8388608,0x8000000,0x80000000]
def s31_QM : List Nat := [1,2,4,8,64,256,512,1024,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,0x10000000,0x20000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 4 4 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff s31_PM s31_QM (toC16 s31_t.cuts) (toC16 (s31_t.kws.map mkKwM)) := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xffffccccffffcccc,0x8888888888888888]]
def s31_P3 : List (List Nat) := []
def s31_D3 : List (List Nat) := decS s31_W 1 [331876]
set_option maxHeartbeats 0 in
theorem s31_I3 : LevelN true s31_T 3 s31_D3 := levelStep_fast (nl := 0) (nx := []) (decH s31_P3 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_X3 := toC16 s31_D3
set_option maxHeartbeats 0 in
theorem s31_N3 : 1 = s31_D3.length := by decide +kernel
def s31_P4 : List (List Nat) := [[4]]
def s31_D4 : List (List Nat) := decS s31_W 2 [0x410265510235]
set_option maxHeartbeats 0 in
theorem s31_I4 : LevelN true s31_T 4 s31_D4 := levelStep_fast (nl := 1) (nx := s31_X3) (decH s31_P4 1 [0]) s31_cfg s31_I3 s31_N3 rfl (by decide +kernel)
def s31_X4 := toC16 s31_D4
set_option maxHeartbeats 0 in
theorem s31_N4 : 2 = s31_D4.length := by decide +kernel
def s31_P5 : List (List Nat) := [[3,5,0,1,4,2]]
def s31_D5 : List (List Nat) := decS s31_W 1 [4260405]
set_option maxHeartbeats 0 in
theorem s31_I5 : LevelN true s31_T 5 s31_D5 := levelStep_fast (nl := 2) (nx := s31_X4) (decH s31_P5 7 [5505825]) s31_cfg s31_I4 s31_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_I5 (by decide +kernel)
def s32_T : Nat := 0x6fafefa06fafefa
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,11,27)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s32_y0 : SliceProp true s32_R s32_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s32_B s8_B s8_L (by decide +kernel)
theorem s32_Y : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨s32_y0,by simp⟩
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26],[0,2,8,16,18,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Y (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864]
def s32_QM : List Nat := [1,4,256,65536,262144,16777216,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff s32_PM s32_QM (toC16 s32_t.cuts) (toC16 (s32_t.kws.map mkKwM)) := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s32_P6 : List (List Nat) := [[0]]
def s32_D6 : List (List Nat) := decS s32_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s32_I6 : LevelN true s32_T 6 s32_D6 := levelStep_fast (nl := 0) (nx := []) (decH s32_P6 1 [0]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_I6 (by decide +kernel)
def s33_T : Nat := 0xaafcffccaafcffcc
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,16,20),(3,0,8),(4,4,20)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
def s33_Z : List SliceD := [(0x5555555555555555,5,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s33_y0 : SliceProp true s33_R s33_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s33_B s13_B s13_L (by decide +kernel)
theorem s33_Y : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  unfold s33_Z
  simp only [List.forall_mem_cons]
  exact ⟨s33_y0,by simp⟩
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,18,19,20,21,22,23,25,27,29,31],[0,1,4,5,16,17,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Y (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,33554432,0x8000000,0x20000000,0x80000000]
def s33_QM : List Nat := [1,2,16,32,65536,131072,16777216,67108864,0x10000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 1023 22 10 1024 0x40100401004010040100401004010040100401004010040100401 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff s33_PM s33_QM (toC16 s33_t.cuts) (toC16 (s33_t.kws.map mkKwM)) := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s33_P5 : List (List Nat) := [[0]]
def s33_D5 : List (List Nat) := decS s33_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s33_I5 : LevelN true s33_T 5 s33_D5 := levelStep_fast (nl := 0) (nx := []) (decH s33_P5 1 [0]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_I5 (by decide +kernel)
def stop_T : Nat := 0x555acfca55f0fff0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,24,25),(1,36,38),(2,0,4),(3,0,8),(4,9,25),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x3333333333333333,9,[2,5,3,4,0],false),(0xff00ff00ff00ff,8,[1,4,0,2,5],false),(0xaaaaaaaaaaaaaaaa,8,[1,2,5,3,4],false),(0x3333333300000000,7,[4,3,2,0],false),(0xffffffff00000000,8,[1,3,2,4,0],false),(0xff00ff00000000,6,[1,4,0,2],false),(0xf0f0f0f0f0f0f0f0,6,[0,4,5,3,1],true),(0x8888888888888888,6,[2,5,3,4],false),(0xc0c0c0c00000000,4,[0,3,4],false),(0xc0c00000c0c0000,4,[5,3,0],false),(0x3300000033,4,[0,2,5],false),(0x8888000088880000,4,[2,5,3],false),(0xaa000000aa,4,[1,2,5],false),(0xcccccccc,4,[2,3,0,4],false),(0xcc00cc00000000,4,[0,2,4],false),(0xcccc000000000000,4,[2,3,0],false),(0xcc000000cc0000,4,[2,0,5],false),(0x88008800880088,4,[2,5,4],false),(0xcccc0000cccc0000,6,[2,5,3,0],false),(0x33003300330033,6,[4,0,2,5],false),(0xff00000000,3,[1,0,2],false),(0xf000f00000000000,3,[1,4,0],false),(0x3300330000000000,3,[0,2,4],true),(0x2222000022220000,4,[2,5,3],false),(0x111100001111,3,[3,2,5],false),(0xaaaaaaaa00000000,4,[4,2,3,1],true),(0x88888888,3,[2,3,4],false),(0x222200002222,4,[3,2,5],false),(0xa0a0a0a0a0a0a0a0,4,[4,5,3,1],true),(0xcccc0000,3,[2,3,0],false),(0x808080808080808,3,[5,3,4],false),(0x33330000,3,[2,3,0],false),(0x202020202020202,3,[5,3,4],false),(0xf000f000f000f0,4,[5,0,4,1],true),(0x3000300030003000,3,[0,5,4],true),(0x555500000000,3,[1,3,2],false),(0x3333000033330000,6,[2,5,3,0],false),(0xcccccccccccccccc,7,[2,5,3,0,4],false),(0xff00ff0000000000,4,[0,4,2,1],true),(0xffff0000ffff,6,[1,3,0,2,5],false),(0xf000f000f000f000,4,[0,4,5,1],true),(0x303030303030303,5,[5,3,0,4],false)]
set_option maxHeartbeats 0 in
theorem stop_y0 : SliceProp true stop_R stop_T (0x3333333333333333,9,[2,5,3,4,0],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y1 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,8,[1,4,0,2,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y2 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[1,2,5,3,4],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y3 : SliceProp true stop_R stop_T (0x3333333300000000,7,[4,3,2,0],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y4 : SliceProp true stop_R stop_T (0xffffffff00000000,8,[1,3,2,4,0],false) := mkSlice (w := 32) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y5 : SliceProp true stop_R stop_T (0xff00ff00000000,6,[1,4,0,2],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y6 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,6,[0,4,5,3,1],true) := mkSlice (w := 4) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y7 : SliceProp true stop_R stop_T (0x8888888888888888,6,[2,5,3,4],false) := mkSlice (w := 3) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y8 : SliceProp true stop_R stop_T (0xc0c0c0c00000000,4,[0,3,4],false) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y9 : SliceProp true stop_R stop_T (0xc0c00000c0c0000,4,[5,3,0],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y10 : SliceProp true stop_R stop_T (0x3300000033,4,[0,2,5],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y11 : SliceProp true stop_R stop_T (0x8888000088880000,4,[2,5,3],false) := mkSlice (w := 19) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y12 : SliceProp true stop_R stop_T (0xaa000000aa,4,[1,2,5],false) := mkSlice (w := 1) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y13 : SliceProp true stop_R stop_T (0xcccccccc,4,[2,3,0,4],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y14 : SliceProp true stop_R stop_T (0xcc00cc00000000,4,[0,2,4],false) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y15 : SliceProp true stop_R stop_T (0xcccc000000000000,4,[2,3,0],false) := mkSlice (w := 50) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y16 : SliceProp true stop_R stop_T (0xcc000000cc0000,4,[2,0,5],false) := mkSlice (w := 18) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y17 : SliceProp true stop_R stop_T (0x88008800880088,4,[2,5,4],false) := mkSlice (w := 3) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y18 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,6,[2,5,3,0],false) := mkSlice (w := 18) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y19 : SliceProp true stop_R stop_T (0x33003300330033,6,[4,0,2,5],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y20 : SliceProp true stop_R stop_T (0xff00000000,3,[1,0,2],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y21 : SliceProp true stop_R stop_T (0xf000f00000000000,3,[1,4,0],false) := mkSlice (w := 44) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y22 : SliceProp true stop_R stop_T (0x3300330000000000,3,[0,2,4],true) := mkSlice (w := 40) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y23 : SliceProp true stop_R stop_T (0x2222000022220000,4,[2,5,3],false) := mkSlice (w := 17) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y24 : SliceProp true stop_R stop_T (0x111100001111,3,[3,2,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y25 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,4,[4,2,3,1],true) := mkSlice (w := 33) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y26 : SliceProp true stop_R stop_T (0x88888888,3,[2,3,4],false) := mkSlice (w := 3) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y27 : SliceProp true stop_R stop_T (0x222200002222,4,[3,2,5],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y28 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,4,[4,5,3,1],true) := mkSlice (w := 5) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y29 : SliceProp true stop_R stop_T (0xcccc0000,3,[2,3,0],false) := mkSlice (w := 18) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y30 : SliceProp true stop_R stop_T (0x808080808080808,3,[5,3,4],false) := mkSlice (w := 3) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y31 : SliceProp true stop_R stop_T (0x33330000,3,[2,3,0],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y32 : SliceProp true stop_R stop_T (0x202020202020202,3,[5,3,4],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y33 : SliceProp true stop_R stop_T (0xf000f000f000f0,4,[5,0,4,1],true) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y34 : SliceProp true stop_R stop_T (0x3000300030003000,3,[0,5,4],true) := mkSlice (w := 12) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y35 : SliceProp true stop_R stop_T (0x555500000000,3,[1,3,2],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y36 : SliceProp true stop_R stop_T (0x3333000033330000,6,[2,5,3,0],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y37 : SliceProp true stop_R stop_T (0xcccccccccccccccc,7,[2,5,3,0,4],false) := mkSlice (w := 2) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y38 : SliceProp true stop_R stop_T (0xff00ff0000000000,4,[0,4,2,1],true) := mkSlice (w := 40) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y39 : SliceProp true stop_R stop_T (0xffff0000ffff,6,[1,3,0,2,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y40 : SliceProp true stop_R stop_T (0xf000f000f000f000,4,[0,4,5,1],true) := mkSlice (w := 12) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y41 : SliceProp true stop_R stop_T (0x303030303030303,5,[5,3,0,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
theorem stop_Y : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_y0,stop_y1,stop_y2,stop_y3,stop_y4,stop_y5,stop_y6,stop_y7,stop_y8,stop_y9,stop_y10,stop_y11,stop_y12,stop_y13,stop_y14,stop_y15,stop_y16,stop_y17,stop_y18,stop_y19,stop_y20,stop_y21,stop_y22,stop_y23,stop_y24,stop_y25,stop_y26,stop_y27,stop_y28,stop_y29,stop_y30,stop_y31,stop_y32,stop_y33,stop_y34,stop_y35,stop_y36,stop_y37,stop_y38,stop_y39,stop_y40,stop_y41,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(12,[]),(8,[]),(34,[]),(16,[]),(35,[]),(24,[]),(10,[]),(31,[]),(14,[]),(23,[]),(17,[]),(21,[]),(40,[]),(6,[]),(26,[]),(15,[]),(41,[]),(13,[]),(5,[]),(38,[]),(36,[]),(7,[]),(20,[]),(32,[]),(27,[]),(25,[]),(3,[]),(33,[]),(11,[]),(28,[]),(30,[]),(18,[]),(3,[(1,1,2),(0,4,0)]),(37,[]),(29,[]),(39,[]),(2,[]),(16,[(0,1,2)]),(1,[]),(22,[]),(19,[]),(0,[]),(3,[(1,1,2)]),(4,[]),(6,[(0,0,1)]),(8,[(0,0,2)]),(6,[(1,1,4)]),(11,[(1,0,2)]),(3,[(1,1,2),(0,4,3)]),(6,[(0,0,1),(1,1,4)]),(9,[(0,0,2)]),(15,[(1,0,1)]),(7,[(1,0,2),(0,3,4)]),(12,[(3,0,1)]),(0,[(3,0,4)]),(2,[(1,1,3)]),(14,[(0,1,2)]),(2,[(0,1,2),(1,5,3)]),(1,[(3,0,3)]),(7,[(1,0,1)]),(7,[(2,0,2)]),(3,[(1,1,2),(2,4,0)]),(0,[(1,0,2),(0,5,3)]),(4,[(0,3,4)]),(10,[(0,0,2)]),(2,[(0,1,2)]),(4,[(3,2,4)]),(1,[(3,1,3)]),(0,[(0,0,3)]),(1,[(0,2,4),(0,5,3)]),(12,[(3,0,2)]),(2,[(3,1,2)]),(0,[(3,2,4),(2,5,0)]),(10,[(2,0,1)]),(2,[(2,1,3)]),(3,[(0,0,3)]),(2,[(2,0,4)]),(7,[(2,1,2)]),(3,[(3,1,3),(0,0,3)]),(4,[(3,0,2),(1,1,2),(0,3,6),(1,5,7)]),(1,[(0,1,3)]),(11,[(2,0,2)]),(4,[(0,3,4),(1,1,2)]),(3,[(3,1,3),(1,1,2)]),(1,[(0,2,4),(3,1,3)]),(3,[(3,1,3)]),(1,[(0,2,3)]),(1,[(3,0,3),(0,1,3)]),(1,[(1,0,1)]),(9,[(2,0,1)]),(3,[(3,2,3)]),(1,[(2,2,3)]),(0,[(3,0,3)]),(2,[(2,2,3)]),(5,[(3,1,3)]),(1,[(3,0,4),(0,1,3)]),(4,[(3,2,3)]),(6,[(2,2,4)]),(0,[(3,2,4),(1,0,2)]),(2,[(1,1,3),(0,1,2)]),(3,[(2,1,2)]),(4,[(0,3,4),(1,0,3)]),(1,[(0,2,4),(2,3,5)]),(1,[(0,1,4),(3,5,3)]),(1,[(3,1,3),(3,5,4)]),(3,[(1,1,3)]),(3,[(2,0,1)]),(1,[(0,1,3),(3,5,4)]),(0,[(0,0,1),(3,5,4)]),(2,[(3,0,1)]),(0,[(3,0,4),(1,5,2),(0,3,4)]),(4,[(0,3,4),(1,2,4)]),(2,[(3,1,2),(1,5,3)]),(1,[(0,2,3),(3,1,3)]),(0,[(2,0,2),(3,5,4)]),(0,[(1,0,2),(0,5,4),(3,3,5)]),(0,[(1,0,2),(0,5,4)]),(0,[(0,1,4),(1,5,0)]),(1,[(2,0,1),(3,5,3)]),(0,[(0,1,4),(1,0,2),(3,5,6)]),(1,[(0,2,4),(0,0,3)]),(2,[(3,1,2),(2,0,4)]),(5,[(2,0,1),(3,4,3)]),(8,[(2,0,2)]),(1,[(0,2,4),(2,3,5),(3,0,4)]),(0,[(2,3,4),(1,5,0)]),(0,[(3,0,4),(3,5,1)]),(0,[(1,0,2),(3,3,5)]),(0,[(1,0,2),(3,3,5),(2,4,6)]),(1,[(0,3,4),(0,1,5)]),(2,[(2,1,2)]),(2,[(1,1,3),(3,0,1)]),(0,[(3,2,4),(1,5,0),(0,1,6)]),(1,[(0,2,3),(3,0,4)]),(1,[(0,3,4),(0,1,3),(3,6,4)]),(1,[(0,3,4),(0,1,3)]),(0,[(0,1,4),(1,5,2)]),(1,[(3,1,4),(3,5,3)]),(2,[(1,2,3)]),(0,[(3,0,4),(1,5,2)]),(17,[(0,1,2)]),(2,[(1,1,2)]),(1,[(0,0,3)]),(1,[(0,2,4),(2,3,5),(0,3,4)]),(2,[(0,1,2),(1,5,3),(0,4,6)]),(0,[(3,2,4),(1,0,2),(2,0,3)]),(2,[(1,1,3),(3,4,5)]),(0,[(1,0,2),(2,0,3)]),(0,[(3,2,3),(1,5,0)]),(1,[(0,2,4),(0,3,4),(0,1,3)]),(1,[(0,2,4),(0,1,3)]),(0,[(0,1,4),(2,0,2),(1,5,6)]),(1,[(0,2,4),(0,3,4),(3,1,3)]),(0,[(0,1,4),(2,0,2)]),(4,[(3,0,2),(1,5,3),(1,1,2)]),(0,[(3,0,1),(3,5,4)]),(18,[(2,1,2),(3,4,3)]),(5,[(1,1,3)]),(0,[(0,0,3),(3,5,1)]),(0,[(2,0,2),(3,0,1)]),(2,[(2,1,3),(3,1,2)]),(0,[(2,0,2),(1,0,3)]),(0,[(2,0,2)]),(19,[(0,2,3)]),(0,[(2,0,2),(3,5,1)]),(0,[(0,0,1),(1,5,2),(0,3,6),(2,0,7)]),(2,[(0,1,2),(1,5,3),(3,4,6)]),(0,[(1,0,2),(3,3,5),(1,4,6)]),(1,[(3,0,4),(3,5,3)]),(0,[(1,0,2),(3,2,3)]),(0,[(1,0,2),(3,2,3),(3,6,4)]),(1,[(0,3,4),(3,1,3)]),(8,[(0,1,2)]),(1,[(3,3,4),(3,5,2)]),(0,[(1,0,2),(2,0,3),(3,6,1)]),(0,[(1,0,2),(1,0,3)]),(0,[(3,0,1),(1,5,2)]),(0,[(1,0,2)]),(0,[(3,2,3)]),(0,[(3,0,1),(0,2,3)]),(0,[(1,0,2),(3,0,1),(0,2,3)]),(0,[(3,2,4),(1,5,0)]),(2,[(3,0,1),(3,5,2)]),(13,[(0,2,3)]),(3,[(3,2,3),(1,4,1)]),(1,[(2,2,3),(3,0,4)]),(0,[(0,1,4),(2,5,0)]),(0,[(3,0,1),(2,5,4)]),(0,[(3,0,4),(0,3,4)]),(0,[(1,0,4)]),(0,[(0,0,4),(2,1,2)]),(3,[(3,1,3),(0,4,0)]),(0,[(3,2,4),(3,5,3)]),(0,[(3,2,4),(3,5,3),(1,0,2)]),(0,[(3,2,4),(3,5,3),(1,0,2),(0,0,1)]),(0,[(3,2,4),(3,5,3),(0,0,1)]),(0,[(3,2,4),(0,5,1)]),(0,[(3,2,4)]),(2,[(1,1,3),(3,1,2)]),(0,[(0,0,4),(1,5,2),(0,1,6)]),(0,[(0,0,4)]),(0,[(0,0,4),(3,0,4)]),(1,[(0,2,3),(2,2,3)]),(4,[(0,2,4),(3,2,4)]),(0,[(0,0,4),(1,5,2)]),(2,[(1,1,3),(3,0,2)]),(0,[(0,0,4),(1,5,2),(3,2,3)]),(2,[(1,1,3),(0,5,2)]),(0,[(0,3,4)]),(0,[(0,0,4),(1,5,2),(2,1,6)]),(0,[(0,0,4),(3,5,3)]),(0,[(0,0,4),(3,5,1)]),(1,[(0,2,3),(3,5,4)]),(2,[(1,0,4)]),(2,[(3,0,2)]),(2,[(3,0,2),(2,2,3)]),(3,[(1,1,3),(1,1,2)]),(2,[(0,1,2),(1,1,2),(2,6,3)]),(2,[(1,1,2),(2,5,3)]),(1,[(0,2,4),(1,3,5)]),(3,[(1,2,3)]),(1,[(0,2,4),(1,3,5),(3,0,4)]),(1,[(0,2,4),(1,3,5),(0,3,4)]),(2,[(2,1,2),(1,5,3)]),(0,[(0,1,4),(2,0,5)]),(0,[(0,1,4),(1,5,0),(0,0,1)]),(2,[(1,2,3),(1,1,3)]),(2,[(1,2,3),(1,1,3),(0,1,2)]),(2,[(1,2,3),(0,1,2)]),(1,[(0,2,4),(3,0,4),(3,3,5)]),(1,[(0,2,4),(3,3,5)]),(4,[(2,3,4)]),(3,[(2,0,3)]),(1,[(0,2,4),(3,0,3),(0,1,3)]),(0,[(0,3,4),(0,0,1),(1,6,2)]),(0,[(0,3,4),(0,1,4)]),(0,[(0,3,4),(0,1,4),(1,6,0)]),(0,[(0,1,4),(1,5,0),(2,3,4)]),(2,[(1,1,2),(2,0,4)]),(1,[(0,2,4),(3,1,5)]),(3,[(0,0,3),(1,1,3)]),(3,[(0,0,3),(2,0,3)]),(4,[(0,3,4),(3,0,2),(1,1,2)]),(1,[(0,2,4),(3,0,4),(0,1,3)]),(4,[(3,3,4),(1,0,3),(1,1,2)]),(5,[(3,1,2),(1,0,1)]),(0,[(3,3,4),(1,0,2)]),(4,[(3,3,4),(1,1,2)]),(5,[(3,1,2)]),(4,[(1,2,4)]),(2,[(1,1,2),(0,1,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,20,21,22,23,24,26,28,30,33,35,38,39,40,41,42,43,46,47,49,51,52,54,56,58,60,62],[0,1,2,3,16,17,18,19,25,27,29,31,32,34,36,37,44,45,48,50,53,55,57,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Y (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,16777216,67108864,0x10000000,0x40000000,0x200000000,0x800000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def stop_QM : List Nat := [1,2,4,8,65536,131072,262144,524288,33554432,0x8000000,0x20000000,0x80000000,0x100000000,0x400000000,0x1000000000,0x2000000000,0x100000000000,0x200000000000,0x1000000000000,0x4000000000000,0x20000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 252 252 67108863 38 26 67108864 0x4000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff stop_PM stop_QM (toC16 stop_t.cuts) (toC16 (stop_t.kws.map mkKwM)) := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xffffffff00000000,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xfff0fff0fff0fff0,0xaaaa0000aaaa0000,0xaaaaaaaa00000000,0xffffccccffffcccc,0xfff0fff0ff00ff00,0xf0f0f0f000000000,0x3030303030303030,0xaa00aa00aa00aa,0xfff00000fff00000,0x3333333300000000],[0xffaaffaaff00ff00,0xa0a0a0a0a0a0a0a,0xff00ff00000000,0xaaa0aaa0aaa0aaa0,0xfff00000ff000000,0xfff00000fff0,0xf000f000f000f0,0xf0f0f0f00000000,0xff000000ff0000,0xf0f00000f0f0,0xffff00000000,0xaaaa000aaaaa000a,0xfffff00000000,0x3030303000000000,0xcfcfcfcf00000000,0xfafafafaf0f0f0f0],[0xfff0fff000000000,0xf0f00000f0f00000,0xaaa0aaa0aa00aa00,0xaaaa0000aaaa,0xffff000000000000,0xffff3030ffff3030,0x3330333033303330,0xaaaa0a0aaaaa0a0a,0xaa00aa00000000,0xff550000ff550000,0xff0aff0aff0aff0a,0xff00fff0ff00fff0,0xf0f0c0c0f0f0c0c0,0xffff303000000000,0xa0a0a0a0a0a0a0a0,0xf0f00000f0f0000],[0xffffcccc00000000,0xaa0aaa0aaa0aaa0a,0xa0a0a0aaaaaaaaa,0xf5f5f5f500000000,0xaa00aaaaaa00aaaa,0xffff0f0f00000000,0xfa00fa00f000f0,0x333000003330,0xfffff0f0fffff0f0,0x55505550fff0fff0,0xf5f50000f5f50000,0x50505050f0f0f0f0,0x55550000ffff0000,0xfff0ccc0fff0ccc0,0xaaaa000000000000,0xf0f3f3f00000000],[0x3330333033003300,0xaa000a00aa000a,0xa0a0a0a00000000,0xa0a0a0a000000000,0xcececececececece,0xeeeecccceeeecccc,0xfffff0f000000000,0xcccfcccf00000000,0xf333f00000000,0xa000a000a000a,0xf0fffff00000000,0xf0f00000f0f0f0f0,0xffa0ffa0ffa0ffa0,0xaaaa0000aaaaaaaa,0x303000003030,0xffa0ffa0ff00ff00],[0xff0aff0aff00ff00,0xfff0f0f0fff0f0f0,0xfff0ccc0ff00cc00,0xfffcccccffcccccc,0xaaa00000aa000000,0xaaaaa00aaaaaa,0xffffff00ffffff00,0xf000f00000000,0x333300000000,0xaa000000aa0000,0xaaaaa0a0aaaaa0a0,0xf000f00ff00ff00,0xcfcfcfcfcccccccc,0xfffcccccfffccccc,0xa000a00aa00aa,0xfff50000ff550000],[0xf0f000f0f0f0,0x5555ffff00000000,0xaaaaaa00aaaaaa00,0xaaaa00000000,0x5550fff05550fff0,0xff50ff50fff0fff0,0xbaba3030baba3030,0xffff000f00000000,0xfff00000ff00,0x5550fff05500ff00,0xfff03030ff000000,0xf0000000f00000,0xf0f0ffff00000000,0xf0f0f0f0f0f0,0x3333303033333030,0xa0aaaaa0a0aaaaa],[0xfff0ff00fff0ff00,0xffffaaaaffff0000,0xff0fff0fff00ff00,0xfcfcccccfcfccccc,0xccffccccccffcccc,0xffffcccccccccccc,0xcececece00000000,0xffff303030303030,0xaafaaafa00f000f0,0xf0faf0fa00000000,0xaaa0aaa000000000,0x3330333000000000,0xf5f5c4c4f5f5c4c4,0xffff3330ffff3330,0xff50fff0ff50fff0,0x3333300000000],[0xcfc0cfc0ff00ff00,0xbaba303000000000,0xfafaf0f0fafaf0f0,0xf0fff0f0f0fff0f0,0xff000000000000,0xff00f000ff00f0,0xa000a000a000a0,0xff00ffaaff00ffaa,0xa0a0a0a0aaaaaaaa,0xffffff00ff00ff00,0xff00ffffff00ff00,0xffff0a0affff0a0a,0xfffff0f0f0f0f0f0,0xff30ff30ff30ff30,0xff00cc00ff00cc,0xff00ffff00000000],[0xff0fff0f00000000,0x5050f0f05050f0f0,0xcfcfcccccfcfcccc,0xf0000000f0000,0xa0a00000a0a0000,0xf0faf0faf0f0f0f0,0xaaaafafa0000f0f0,0xf0f0c0c0f0f0f0f0,0xff0aff0affaaffaa,0x30ff303030ff3030,0x3030f0f0f0f0,0xaaaa0a0a00000000,0xfff00000fff0fff0,0xffaa0000ff00,0xaaffff00000000,0xf0a0f0a0f000f00],[0xfafaf0f0f0f0f0f0,0xff00ffaaff00ff00,0xff000f00000000,0xcece0000cece,0xfff50000fff50000,0xfff03030fff03030,0xfff0ccc0fff0fff0,0xffffcccf00000000,0xcfc0cfc0cf00cf00,0xaafffa00aafffa,0xffaa0f0aff000f00,0xaaa00000aaa00000,0xfff03030fff00000,0xfff0fcf0fff0fcf0,0xfff0303000000000,0xf0f05050f0f05050],[0xf000f000000000,0xf0f0000ffff0000,0x5f5f5f5f00000000,0xf0f00000ffff0000,0xf0f0f000f0f0f000,0xffaaff00ffaaff00,0xa0a00000a0a00000,0xff55ff5500000000,0xf0f0c0c0f0f0c0c,0xffff555500000000,0xff0f0000ff0f0000,0xff0fff00ff0fff00,0xf0f0fffff0f0f0f0,0xf050f050f050f050,0x5f5f00005f5f0000,0xffffff0000000000],[0xf0f000000000000,0xf0f0f000f0f0f00,0xf000f0f0f000f0f0,0xf0faf0faf0faf0fa,0xf0f0fafaf0f0fafa,0xf0f0000000000000,0xa0a0aaaaa0a0aaaa,0xaaaaaaaaaaaa,0xf5f5ffff00000000,0xa0affff00000000,0xf0f0fafaf0f0f0f0,0xa0affff0a0a0a0a,0xffff000affff000a,0x55555050fffff0f0,0xf00ff00000000,0xf0ff0f00f0ff0f0],[0xfa00f000fa00f0,0x555f555f00000000,0x55f555f500000000,0xff00f000000000,0xff00f000f000f0,0xe0e0c0c0e0e0c0c0,0xc0f0c0c0c0f0c0c0,0xccffcccc00000000,0xf0f0c0c0ffffcccc,0xff55ffffff00ff00,0xffa0ffa0ffaaffaa,0xfff0ff00ff00ff00,0xfff5fff5ff00ff00,0xf000000ff0000,0x5f005f00000000,0xf500f500000000],[0xaa00a000aa00a0,0xaa000000aa00aa,0xa0aaaaa00000000,0xaaa0aaa0aaaaaaaa,0xaa0aaa0aaaaaaaaa,0xa0aaa0a0a0aaa0a0,0xaaaa0a0a0a0a0a0a,0xa0a0000aaaaaaaa,0xaa0aaa0aaa00aa00,0xaaaaa0a0a0a0a0a0,0xa0aaaaa0a0a0a0a,0xfff0ffff00000000,0xfff0ff00fff0fff0,0xffffcfcf00000000,0xfafaf0f000000000,0xcfcf0000cccc],[0xcfcfcccc00000000,0xfff0ffffff00ff00,0xf0fff0f000000000,0xff00fff0fff0fff0,0xeeeecccc00000000,0xf0f0c0c0c0c0c0c0,0x8a8a8a8a00000000,0xfcfccccc00000000,0xaaaafffaaaaafffa,0xffa0ffa000000000,0xff0aff0a00000000,0xfff5fff500000000,0xf0f0c0c000000000,0xfff0fff0fff0,0xaa0aaa0a00000000,0xaaaaa0a000000000],[0xa000aaaaaaaaa,0xfff00000ffff0000,0xcecececeeeeeeeee,0xff55ffff00000000,0xfafaaaaaf0f00000,0x3131313100000000,0xaaa0a0a0aaa0a0a,0xaa0000aaaaaaaa,0xa0a3b3b00000000,0xfafa5050f0f0f0f0,0x30ba303030ba3030,0x5a5a5a5af0f0f0f0,0xaaa0aaaaaa00aaaa,0x30ff303030303030,0x75753030ffff3030,0xff500000ff500000],[0x555f000055ff0000,0xbaba303030303030,0x5555aaaaffff0000,0xffaaff0aff00ff00,0xfffafffaff00ff00,0x30ff303000000000,0xaa00aaa0aaaaaaaa,0x555fffff00000000,0xaffff00000000,0x303f303f00000000,0xfffdccccffddcccc,0xfff5ccc4ff55cc44,0x5555ccc45555ccc4,0xaaaa333aaaaa333a,0xaa333a00aa333a,0xaaa03330aaa03330],[0xaaaa333b00000000,0xff55ccc4ff55ccc4,0xaaaa333a00000000]]
def stop_P4 : List (List Nat) := [[80,0,10,11,38,25]]
def stop_D4 : List (List Nat) := decS stop_W 11 [0x46d1fc512d3013a5,0x5dd5096792975419,0xa52302a6dd52602a,0x93297db56307dd2,0xd013a5290d0102d5,0x2a5268dd02a51912,6490589]
set_option maxHeartbeats 0 in
theorem stop_I4 : LevelN true stop_T 4 stop_D4 := levelStep_fast (nl := 0) (nx := []) (decH stop_P4 9 [0x254102130]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_X4 := toC16 stop_D4
set_option maxHeartbeats 0 in
theorem stop_N4 : 11 = stop_D4.length := by decide +kernel
def stop_P5 : List (List Nat) := [[3,0,4,6,8,11,38,10,15,33,254,258,50,9,7,65],[12,80,16,1,256,48,259,260,252,49,253,25,23,261,24,20],[255,141,2,41,257,262]]
def stop_D5x0 : List (List Nat) := decS stop_W 32 [0x571a620960b1d496,0x6209190751d66790,0x30876c5240f5d19a,0x513a6209190102d6,0x980d513a61980db9,0x4a3a6432957db641,0x9b9051ecd619b901,0x184a62cb6574961,0xa5b93017c3a619b9,0x636d593164196a14,0x51fcd6462958bb62,0x90513ac0d661d190,0x6302a6419301fc61,0xb620962974962e5d,0x96329876209307d,0x602a8c6419010dd5,0x9301641901fc5209,0x5212db93016236d5,0x9602a4964790a969,0x19051b0d3a620]
set_option maxHeartbeats 0 in
theorem stop_I5x0 : LevelN true stop_T 5 stop_D5x0 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 63 [0x7469163a65c959c9,0x7920959e929d9169,0x1351890404080809,0x53919292a9994994,0x918924098274a108,0x2a93030f]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x1 : List (List Nat) := decS stop_W 32 [0x3291db60936a2975,0x396308a969c96094,0x43089a4a6259310c,0x1901620961d19016,0x990d01fc621dd61d,0x3d1624c0149c9641,0x2091901b0d624638,0x1b0d62091901c0d6,0xd1901c0d62a0d190,0xeb626052a06d62a0,0x260b05ea62602a8c,0x65a7496260b052a6,0x95762602a49eb624,0x1659790169546792,0xdb9162091980db9,0x9513a71d62a0d198,0xd51646790769619b,0x8624b46149624616,0x9b901393a64b4631,0x6593164b4318d961,587]
set_option maxHeartbeats 0 in
theorem stop_I5x1 : LevelN true stop_T 5 stop_D5x1 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 42 [0xa06a29293943945a,0x77a2a910409491a0,0x3635303019671212,0x59490498a6]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x2 : List (List Nat) := decS stop_W 32 [0x14a3a6242dd19016,0x19b9013a63d6b930,0x17c3a62302aa9eb6,0x2302a26deb619b90,0x184a620970d3076,0x907627b6302a6b93,0x6209190749620967,0x6d90d16419089a4a,0x21912db901624194,0x73d18621990d0176,0x962b905102d64190,0x4679739620967e94,0x5931624073d19a62,0x1951b0d71d62656d,0x91621951c0d71d62,0x4793016c60946792,0x9013a60979302976,0xd19b9013a60919b,0x291fc62679570a6a,0x2a526302a3dd6463,150576]
set_option maxHeartbeats 0 in
theorem stop_I5x2 : LevelN true stop_T 5 stop_D5x2 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 50 [0x31097922ab909f98,0x891a10a053195399,0xa65249a8798d9e91,0x165391956919490a,0x4323bab97]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x3 : List (List Nat) := decS stop_W 4 [0x59301624383d1d96,0x2a6256d59301624b,40043741]
set_option maxHeartbeats 0 in
theorem stop_I5x3 : LevelN true stop_T 5 stop_D5x3 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 7 [0xca7b9172a2]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5 : List (List Nat) := ((stop_D5x0 ++ stop_D5x1) ++ (stop_D5x2 ++ stop_D5x3))
theorem stop_I5 : LevelN true stop_T 5 stop_D5 := (LevelN_append (LevelN_append stop_I5x0 stop_I5x1) (LevelN_append stop_I5x2 stop_I5x3))
def stop_X5 := toC16 stop_D5
set_option maxHeartbeats 0 in
theorem stop_N5 : 100 = stop_D5.length := by decide +kernel
def stop_P6 : List (List Nat) := [[3,0,4,12,8,6,7,11,9,15,5,50,33,38,2,1],[23,16,10,48,57,53,31,24,29,25,65,20,26,46,18,74],[52,35,28,19,49,40,45,61,275,273,47,333,13,300,309,304],[253,286,294,263,325,341,284,302,344,60,268,339,292,334,27,17],[326,281,51,287,288,43,323,256,254,79,266,327,264,311,78,282],[276,301,347,305,252,22,260,274,285,332,298,314,322,303,312,54],[319,164,349,348,265,340,289,331,307,258,261,293,277,324,283,270],[313,343,320,308,21,217,315,123,345,272,255,228,257,310,330,295],[306,342,296,297,135,337,338,299,335,259,30,317,321,234,84,153],[241,316,144,181,82,98,329,290,269,346,318,336,350,125,239,62],[101,218,267,271,262,166,238,184,91,244,328,291,278,195,90,150],[157,242,279,280,230,351,141]]
def stop_D6x0 : List (List Nat) := decS stop_W 32 [0x199aa7231c01a5d6,0x97247905a962303b,0xa3058a974601869f,0x301743295f2d1647,0x973020d587624b46,0xb305ea62461a939f,0xcaa62308ad1d1620,0x74301869db723016,0x301fbd627b41b301,0x9f972430cd051724,0x24308a9397246183,0x518c9725930510c7,0x9641930184a76329,0x25930ec164b43019,0x9307696243011cd6,0xd1d9646329587747,0xa7243512cd6243d1,0x3113d39746790511,0x3a746308a9697246,0x19b93051]
set_option maxHeartbeats 0 in
theorem stop_I6x0 : LevelN true stop_T 6 stop_D6x0 := levelStep_fast (nl := 100) (nx := stop_X5) (decH stop_P6 139 [0x508c2a5050090190,0x599c9a9c72a4954d,0x7919790895a191d0,0x4b19299192e9f9e9,0x140a4140a4060192,0x945946a3aaa3a489,0xac9a074934941941,0x59cc09bc83a964d3,0xb908908908089dc8,0x74d497905a202b90,0xb85495b794979749,0x5950a1d70faa9da6,0x369497b549194975,0x4b1d8b52a7ba76]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x1 : List (List Nat) := decS stop_W 32 [0x60149741930513a7,0x15d6230176c627b4,0x9a7430186c623017,0x190151d720941901,0x5162ca31c0162094,0x2cb305749720b2b0,0x19a4a7259305a16,0x6972659139496243,0x6a295121d6463087,0x9c974c1d32951874,0x24308a9da7263183,0x3510a74632958a97,0xa620979307627a59,0x9461e9f974190184,0x172097a59301720,0xdb9516241d7a593,0x172460b51e972198,0x57490a724190b05,0x14962605749c9726,0x2465a9490a72ca46]
set_option maxHeartbeats 0 in
theorem stop_I6x1 : LevelN true stop_T 6 stop_D6x1 := levelStep_fast (nl := 100) (nx := stop_X5) (decH stop_P6 164 [0x4a0964a64a861794,0x96e989e964aec096,0x95c1d5955989e968,0x9fc84dd1d19bec50,0xb90abf94f96260e,0x3060c90babc302b9,0x5700d72060c90c90,0x4d3409343a955ba9,0xa1572a82a7493499,0x79cb71a29bb1a491,0x4e1d590971a791a5,0xcc40920d310d5909,0xf1d15151a4d2430d,0xaa059059202d3130,0x70299272699675a,0x69769040d70207]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x2 : List (List Nat) := decS stop_W 32 [0x298762cb4651497,0xfa727b6301aa7093,0x3291839743012c69,0x51772438739d9746,0x62b5d3016962cb63,0x635870a72465a149,0x9014a62b93013962,0x7305789991a7219b,0x63012a736a05871a,0xd62462951bb7209,0x1d190516419014ae,0xfa624190513cd726,0x24605ea497209307,0x3d1d16246052a497,0xd64196a29516246,0x2096302a6259301f,0x513a625930163d6,0xb172b93017c619b9,0x4679016962479303,0x467a318397]
set_option maxHeartbeats 0 in
theorem stop_I6x2 : LevelN true stop_T 6 stop_D6x2 := levelStep_fast (nl := 100) (nx := stop_X5) (decH stop_P6 210 [0xbd94d9994e9992ab,0x10a1d9fa99d94cbd,0xc4d2abb4d7838896,0x807eb07080619619,0xa0390a0fba97080,0x3393130d3163d4d1,0x198a0c3a50d12d31,0x269569560d2698a5,0x9009070d0901c25,0x1af4d2a02ae4d040,0x9741a1941a41a429,0xd2060d280d6924bd,0x3434310d40202022,0x6932d21296191191,0x1291212905d19929,0xd297a29490d1297a,0x2d15d39619119142,0x2d92d82d72d62d5,0xab1dca1010469a2d,0x7c2d0707b2dc1d1,0x5049075b8c070c2d,0x8380a0d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x3 : List (List Nat) := decS stop_W 32 [0x5931619b90295187,0x162ca467a3172ca6,0x64c3291726c5d593,0xa8c724605ea8c724,0x62093079b6246052,0x2918da74790169f9,0x3a62cb6593517463,0x24607da497419051,0x5d4d7679305871a7,0xcd62096329177230,0x4605b1d497243014,0x7896209462914972,0x6094632918727b30,0x4d5d3016265935a1,0x18972e1d63052a72,0x960149c9724b430,0x145d7243016c4972,0x3058a9c972097930,0xc30174629518f972,0x241b30bc77247a4]
set_option maxHeartbeats 0 in
theorem stop_I6x3 : LevelN true stop_T 6 stop_D6x3 := levelStep_fast (nl := 100) (nx := stop_X5) (decH stop_P6 152 [0x2d060606063930d3,0x2060606060e2d08d,0xd124b1f2d598025d,0xd95d95d932d29980,0x9280805050505d95,0x7643909390939097,0x4f98a9953a7692f9,0x9fa0b3a4f94f94f9,0xb0da96a920a04a27,0xac0d196a0b869a96,0xb9fa81b2c16a196,0x97391702b90b90b9,0x60d05a8948941423,0xc8b2a4979653c269,0xea5a59493491]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x4 : List (List Nat) := decS stop_W 32 [0x3015cd6436a29576,0x291724638a939724,0xd659329172096593,0xa72e5d6301c97241,0xa949719b9029513,0x2096301b1d720946,0x51a9724190f5d16,0x2190519af1d7242b,0x7694972460739497,0x1624629574972460,0x2ca3013c64679295,0x2d463162ca593016,0x1fc62c5d5930162e,0x97243d5930162430,0x1b307697241b3073,0xd0516430769fa624,0x7246387397253d6c,0x301db7241905751d,0xd96246058bb72094,0x1d59305172e2d431,46]
set_option maxHeartbeats 0 in
theorem stop_I6x4 : LevelN true stop_T 6 stop_D6x4 := levelStep_fast (nl := 100) (nx := stop_X5) (decH stop_P6 160 [0xda4dadb4da4e948a,0x7939237370890d0d,0x38948941b903d392,0x6929763969312d39,0x59013da96a929b0d,0x59061059070d5901,0xd0b2692997269976,0x3730323d6b3aa323,0xa04640a349302c,0xa020a0202020291d,0x45940a459435d00,0x794794eadaeaca06,0xf96f9647977900d4,0x1a94c7a976f96f96,0x801c4969f0de0dfc,0xca792ca2]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x5 : List (List Nat) := decS stop_W 32 [0x8710d624305a7897,0x974c1d3018697305,0xa969c9743c4d0186,0x16260b0511a72301,0x9019a39709436a29,0xa97436a1ac696241,0x3029589a74302958,0x17cd74302958bb74,0x724308cd16241905,0x93ab07620963087,0xa076209302974972,0xd7243057db720936,0x6791396241905102,0x9cd66301869c9724,0x209301a9c9723051,0x186964329518db7,0x972419019a7c7593,0x4d305772605106dc,0xa74793020d51724f,0x467a351746329184,203]
set_option maxHeartbeats 0 in
theorem stop_I6x5 : LevelN true stop_T 6 stop_D6x5 := levelStep_fast (nl := 100) (nx := stop_X5) (decH stop_P6 143 [0x569198ac0d8a5141,0x55c43aaa45d33a8a,0x1b41bdb4093268b3,0xa53abae9013d4f0d,0xc091cf9babc37353,0x75fa729bb9950896,0x9419d919d9197894,0x55d0b995797c4196,0x94ae0d29db4a294a,0x33d16c1d0de0d4a6,0x806074c08078001d,0x8b49365d490a4980,0xd0539c93a5895a9,0x92692a1011d5c95a,0x598cc8375d87919d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x6 : List (List Nat) := decS stop_W 32 [0x9897219b935171d7,0x479305ea72ba3073,0x18d972416d305172,0x241b30540d72ca43,0x510a72470d30577,0x97260b051c97260b,0x49c9eb7209419014,0xb62436a0cc772601,0x47a30ec16432951d,0x570a724657e9497,0xa72091901762793,0x6593150d62467951,0x295a162659314a62,0x16246d5d3017463,0x1990d301720919b9,0x5ea724651bbe9724,0xd19b901624acd30,0x896209470d30172a,0x52a49c972333d07,0x3187479308769726,182854]
set_option maxHeartbeats 0 in
theorem stop_I6x6 : LevelN true stop_T 6 stop_D6x6 := levelStep_fast (nl := 100) (nx := stop_X5) (decH stop_P6 139 [0x1d643d4904919915,0xcd92a1280d4b31d2,0x9a8a2999141d3c27,0x99a0f0d3085dd0d0,0xd9b1fb4972b20900,0x953d1fc09109e933,0xb96b969fb4943d80,0x95dc9316b916b9c9,0x3138233932c93c93,0x3d63d9b239593138,0x5a5d839183d39017,0x391f1da3d93d4921,0x9e919e931d39182d,0x2991241d11d19e91,0x1d861803a59953a7,5]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x7 : List (List Nat) := decS stop_W 32 [0x5935a172465a1f96,0x13a7246301fc7246,0x1b30571a76593295,0x35a16219b9051772,0x99647a305a16467a,0xb9051b0d7419014a,0x7219b9051c0d7219,0x3d05162419051bb,0xa64790169fa64bcd,0x19051b0d72657490,0xa97436a015c69724,0x46329ec162ca4631,0x51c0d746329513a7,0x7209793087724190,0x519a726052a8cc9,0x219b95171d6219b9,0x949c962431c05a17,0x97460d0186962613,0x308a969625930183,0x922d62659139f964,2513171]
set_option maxHeartbeats 0 in
theorem stop_I6x7 : LevelN true stop_T 6 stop_D6x7 := levelStep_fast (nl := 100) (nx := stop_X5) (decH stop_P6 175 [0xb90b90b90202020,0x3d3594659f2d20b9,0x8383809101d01eab,0x1010404040843093,0x2dc3d93db5d2a01d,0x4069062dd3da3d5,0x969a9404040aa069,0x96a969aba969a97a,0x5aaa6caa6c5aa96a,0xb3d313831380709b,0x3d11d75799563d3b,0xdc3d7a3b7a29912e,0x302020a2d7ac5dd3,0xc950952a59559020,0x208c7575ba79a010,0x32361d0602602060,0x361d3161d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x8 : List (List Nat) := decS stop_W 32 [0x6301c9724301ccd6,0x962301a9c9eb727b,0x46310c3974b4301e,0x29518743088b6962,0xa7b9302951875930,0x31393a7265931393,0x77243019a397246,0x91930177209436a,0xb307624305a1a972,0x7430769899972091,0xe4d1996230510cc9,0x97209307e9497430,0x93018da746790186,0x5187436a2914a625,0xa724b463167a5930,0x5930186976305871,0x31d96dc43518d976,0xc72430ec1a9724b4,0xab0d2d16243019a7,0x43ab05a1643]
set_option maxHeartbeats 0 in
theorem stop_I6x8 : LevelN true stop_T 6 stop_D6x8 := levelStep_fast (nl := 100) (nx := stop_X5) (decH stop_P6 132 [0x1642d09309209309,0x89089059071d6896,0xd975d95d9ac16890,0x939b90b939dc3c93,0x9954d5dba039b90b,0xea6a296a00957c09,0x850d4ea6ae5d196a,0x5aa572b599691927,0xd34343f5d349a0c9,0x27a51d40d2c93410,0x77a07ae2dd2d27a1,0xc9a957ba979879a9,0xd185999c9506d339,0x40191821]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x9 : List (List Nat) := decS stop_W 32 [0x6351872096317e97,0xd72659301f0d7dc4,0x510cf97265930163,0xa7259301da3a7240,0x3b78962419019a4,0xb87624603b149723,0xda724618b3962303,0x980db9517243010c,0x49624613901d6241,0x243010c397209607,0xd497259301393a7,0x436a087697246054,0x9589a720943010c7,0x7241990d01641902,0x73d1620919b9301,0x2a0d19b930172419,0x1e94972419057497,0x209631e9aa720946,0x905174375d018697,0x2460b295172461d1,0x2464c01497]
set_option maxHeartbeats 0 in
theorem stop_I6x9 : LevelN true stop_T 6 stop_D6x9 := levelStep_fast (nl := 100) (nx := stop_X5) (decH stop_P6 141 [0xa23923924932b269,0xba20d09bae98f3dc,0x94a29e9c0d4a294a,0x91a291a764a294a2,0x5919ae9ec41a41ae,0xd019a5919a5919a7,0x2082020104daa173,0x762b0b7699b0d670,0x3453a0c00d420176,0x6d3916d153dba20d,0xe1de93f3d15136d2,0x61381d70d381d313,0x92b87c151381d313,0x5acad1d05a5c0916,0x3c767346d2]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x10 : List (List Nat) := decS stop_W 32 [0x3018697308a87696,0x7479301ac697460d,0x679017470d301869,0x7419b90513a72094,0x3078b62093078999,0x5d7264c301aa7209,0x5932951872430180,0x9013962635a1c966,0x723052aa9c97219b,0x9513a7593029513a,0x7246a939496b9302,0x6790577247930739,0x491a72592b051624,0x7467929518726057,0x9af1d7242b051dcd,0x620930700d623051,0xb0b305172093079c,0xa74973057fa1a62c,0xa624673949624305,0x30873c6967930571]
set_option maxHeartbeats 0 in
theorem stop_I6x10 : LevelN true stop_T 6 stop_D6x10 := levelStep_fast (nl := 100) (nx := stop_X5) (decH stop_P6 176 [0x52af9795f95e9f95,0xb580952a58309509,0xd398a39756952c8b,0x5d9550d456d04d83,0x3b8a10a1d95d95d9,0x102020202c966d37,0xd72d391039010160,0x37924d3933971d14,0xc69494c706707039,0x623b67b6bfb5bbb4,0x3b76d7aa299272a2,0x9296a296ab2d6a29,0x1931d29196a296a1,0x4747947929919294,0xb7a96eb28a479479,0x491a49a96a96a96e,0x9457b491a4979497,0x7943a79479486df]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x11 : List (List Nat) := decS stop_W 32 [0x4301a97243083d16,0x4a625930150d62ca,0x2459305a17259301,0xc301c96259301eb6,0xc97243d4301a9724,0x93014a623052a26d,0x1839724635a1772b,0x430186965d724679,0x84a9b62659318397,0xb67a5930513a7430,0x19b9017c626302ae,0x291724305f2d772,0x6259790516094793,0x5930123d64b43018,0x52a7245930ec172,0x720936a08772ba63,0x9305ea624635a1a9,0x2aeb72593052a625,0x724b430149726301,0x479302957]
set_option maxHeartbeats 0 in
theorem stop_I6x11 : LevelN true stop_T 6 stop_D6x11 := levelStep_fast (nl := 100) (nx := stop_X5) (decH stop_P6 207 [0xd22d5a895c5a895a,0xab90895a895a89a1,0x3c90ab90ab90ab90,0x96120823c9396dc9,0x613c6190d51b9c9b,0x4234d14d467a11b1,0x24d31339dc3a6d12,0xd3a595c872eb0708,0x944dac344d3c9b6,0x29c6d23934093093,0x3d212903d290d292,0x92291292992934de,0xca010297a2947a2,0xb2ccb89c4a92dca1,0x190a0d1901901901,0xd51d898098909009,0xc93c939c93890921,0x4589691420108313,0x5151515070c190c5,0xd41d299652195151,0x940d0d6d99299971,0xda6bcb4]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x12 : List (List Nat) := decS stop_W 3 [0x16c9962435a17d97,0x22b051a9c97430]
set_option maxHeartbeats 0 in
theorem stop_I6x12 : LevelN true stop_T 6 stop_D6x12 := levelStep_fast (nl := 100) (nx := stop_X5) (decH stop_P6 10 [0x959096095909108]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6 : List (List Nat) := (((stop_D6x0 ++ (stop_D6x1 ++ stop_D6x2)) ++ (stop_D6x3 ++ (stop_D6x4 ++ stop_D6x5))) ++ ((stop_D6x6 ++ (stop_D6x7 ++ stop_D6x8)) ++ ((stop_D6x9 ++ stop_D6x10) ++ (stop_D6x11 ++ stop_D6x12))))
theorem stop_I6 : LevelN true stop_T 6 stop_D6 := (LevelN_append (LevelN_append (LevelN_append stop_I6x0 (LevelN_append stop_I6x1 stop_I6x2)) (LevelN_append stop_I6x3 (LevelN_append stop_I6x4 stop_I6x5))) (LevelN_append (LevelN_append stop_I6x6 (LevelN_append stop_I6x7 stop_I6x8)) (LevelN_append (LevelN_append stop_I6x9 stop_I6x10) (LevelN_append stop_I6x11 stop_I6x12))))
def stop_X6 := toC16 stop_D6
set_option maxHeartbeats 0 in
theorem stop_N6 : 387 = stop_D6.length := by decide +kernel
def stop_P7 : List (List Nat) := [[0,3,5,2,8,1,4,12,6,11,7,15,9,10,23,24],[16,25,29,46,20,13,26,19,22,30,28,14,47,33,18,45],[54,35,38,40,17,51,48,21,71,52,43,31,49,27,41,82],[70,62,58,90,42,61,173,36,60,130,78,74,88,34,609,124],[102,95,84,76,606,96,591,129,462,112,335,404,599,32,553,147],[106,489,596,145,85,597,100,132,406,321,464,320,103,255,340,377],[445,601,523,281,392,393,297,83,312,325,426,277,532,607,317,368],[268,428,366,626,458,566,363,554,526,390,136,39,306,303,592,394],[116,114,578,77,91,463,542,328,567,490,540,550,572,50,589,457],[379,355,259,557,432,484,360,356,120,301,357,528,421,342,423,331],[600,324,314,588,296,502,548,282,416,402,412,403,261,292,451,420],[319,347,253,79,413,329,269,504,514,272,574,492,305,570,310,417],[382,302,376,256,315,336,146,313,373,65,304,276,590,459,635,602],[474,527,461,433,538,37,435,610,437,418,623,409,448,316,322,427],[367,453,519,429,475,155,119,387,63,520,460,565,576,260,383,300],[271,614,476,229,395,307,133,293,346,280,530,636,111,361,632,411],[380,221,558,617,285,318,216,547,549,522,480,505,582,629,615,593],[511,534,579,533,513,442,497,171,468,491,235,233,603,506,98,541],[543,618,267,455,440,415,446,441,365,388,434,555,559,544,551,556],[586,422,295,487,436,143,374,362,598,279,350,482,483,637,525,622],[121,515,494,67,573,503,414,299,568,546,327,332,348,452,122,337],[246,616,450,471,294,330,341,509,535,358,443,265,408,264,339,560],[493,349,531,398,410,274,545,311,581,495,499,584,621,298,286,263],[288,287,624,524,257,101,630,477,369,583,172,613,518,338,278,262],[227,254,375,634,539,273,353,631,628,345,352,371,105,344,222,237],[142,430,507,516,86,449,107,289,290,466,384,479,126,291,501,571],[562,270,580,378,537,595,605,397,258,611,401,104,419,438,391,407],[481,473,454,125,456,226,529,521,245,517,323,192,536,55,252,472],[608,396,326,308,627,372,575,625,512,108,619,168,638,585,510,633],[620,196,223,183,563,386,194,240,113,399,175,334,199,485,486,470],[309,500,343,508,469,210,152,400,180,604,266,188,354,564,444,283],[351,425,561,169,138,284,151,478,447,424,569,333,431,439,405,167],[207,206,134,219,251,185,186,231,275,381,465,370,364,496,552,577],[359,467,224,144,389,488,587,385,208,200,59,243,594,44,498,612]]
def stop_D7x0 : List (List Nat) := decS stop_W 32 [0x5108d7243f7d0517,0x1d82430873972430,0xa301da72436a051a,0x8972430bc7897247,0x2430cc8772430cc7,0x20d51772430579b7,0x88243c4d05188230,0x3058ea724318d051,0x8a1643020d518724,0x2430511d4972ca30,0x1b1d82430540d497,0x2479301397246305,0x5187230513ca1d7,0x724305a16b74332d,0x3051997246329139,0xd74302914a997dc4,0xd305149724305128,0x7da8243057fa7238,0x305110daa7246301,0x515c72479051f972,2633008]
set_option maxHeartbeats 0 in
theorem stop_I7x0 : LevelN true stop_T 7 stop_D7x0 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 432 [0x4242424202195a42,0x2424242342194242,0xa49994242425a424,0xa8a99398a998af98,0x8aa901df0d8a54d6,0x5a81a19dd00d9979,0xaa64d29aabbaa3aa,0x9aa29aa3aa29aa29,0x20274d020202aa2,0x90202025020202f9,0x85add8795879202f,0xa79849798f979879,0x8028bdd080849798,0x902492080884d082,0x2592020299094d24,0xc92cdd2941a7ba7,0x3449847949979879,0xdd2434994345ddd4,0x492323299294d49e,0x513ea3ea34914963,0x6856816151515151,0x505019a4d6868598,0xedda19da6a5fdd0,0x4d39139109391da5,0xa18939139b4d1095,0x2a29941ed29a3918,0x2298f92982985298,0x101010101010101,0x73907011d7070739,0x971b70703971b21d,0xc929629629c96c92,0x747474b747394629,0x5902b59492b74c4d,0x594121212121592b,0x10d8a45945946a40,0x1909130d5945920d,0xad4d991191090109,0x9520202025201966,0xe4de98c98e9840dc,0x7941ed8c9]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x1 : List (List Nat) := decS stop_W 32 [0x3018da82430510c7,0xf9724305148d7246,0x460169f972460139,0xec1624302951a982,0xa725930513a72430,0x5930511a72430513,0x111d724305158d72,0x82305168d62308a5,0x951bb8243029519a,0x84302951fa724302,0xa29518724305872c,0x9743029518f98436,0x305a14972ba30578,0xb149724613949624,0x724305178d724303,0x1a969824305d4d1,0x1624305188d72463,0x4305198d7246331d,0x1b8d7243051a8d72,0x2430d2d1624305]
set_option maxHeartbeats 0 in
theorem stop_I7x1 : LevelN true stop_T 7 stop_D7x1 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 407 [0x1dd9ba31dd9f4dd9,0xd2edf4dd9ebead93,0x94b394ed31dd93e,0x905d395ed75a397,0x4d94395a7925d15d,0x14994d94d94d94d9,0x101015b160101016,0x707679c070101010,0x20a07041d7076070,0x93b093b35d20a70a,0x3940d339f9393390,0xa59645d895989393,0x9297ed596ed89592,0x5929592959329591,0x5905929592942919,0x55951d059890590,0x5929195929592959,0xa80a80a80a85929,0x729731ac91a080a8,0xb9ed3b8ed7293b69,0xaed64955d5a723b7,0x9412a10941e9165d,0xaa928aa96a141410,0x929d929d929d929c,0xd9429498e29d929d,0x9a4b55d29bedd929,0x71d2c2522c61d9a7,0x1091091091022cf9,0xd109139175d09109,0xd093950d09ba0985,0x81da5d85d95d09ce,0x397a77ac5d6b5d7a,0x1980980980980986,0x515809d5dded8098,0x4d99a341b9151b91,0x994d94d943449eed,0x97093b0943499434,0x42424f5d23be5d70,0x96092a09240a4242,0x269262a6396092a3,0x2912916129269269,0x7917915179151516,0x793793a8e3]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x2 : List (List Nat) := decS stop_W 32 [0x7698972430739897,0x1620b30510a72430,0x393d51d972430c8d,0xcfa82436a51ac724,0x43014a9962430512,0x3013972467a31397,0x1624303b1997247a,0x4601daf972430e4d,0xe8d162430d8d162,0xd9843ab051997243,0x4630173982430587,0x710d724630176982,0x823051742d723051,0x18398436a05181a,0xd746302951882463,0x3029518843051810,0x1da72430f8d16419,0x2c2d463017246329,0x8ac6972409d30517,0x24c1d3051884301]
set_option maxHeartbeats 0 in
theorem stop_I7x2 : LevelN true stop_T 7 stop_D7x2 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 428 [0x8a6a006d6a04906a,0x6af906a016df9049,0x2f90226d020271d0,0x619636d5691d2020,0x195619fed6546d65,0x9319319356c956d6,0xfdd927570757571,0x76d71a266d42d942,0x6096394b3909395a,0xfd391fd739197397,0x3971b786d0aa1d72,0x93297297071971b7,0x729397293fd8a5b2,0x1939093987297293,0x94fd39193996d193,0x3ea3ea3f93193931,0x16160101615fd3ea,0x1931931931901010,0x2489398939893989,0x94394c94c94394c9,0x1da946fd5494c94c,0x6a0091901caa9ca0,0xb1d6a496a191090,0x709a6d69c019619,0x1d6d1d2c1d497276,0x22919229f929262e,0x9052922919b6d229,0x790579079505790f,0x97fd5a4c6d24fbd9,0xd392ed75a0973730,0xa79e6d3921d309d6,0x1d1b096935de9735,0xf9383834f6d3e932,0xede975838b6d5383,0xde931be93407d298,0x193193891931948f,0x5d7399fd70707390,0x3905057370707391,0x9213903901905390,0x8329921219911919,0xd38e9cfdbfd38afd,0x97d95d9829817d66,0x35efddfdd9e931dd]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x3 : List (List Nat) := decS stop_W 32 [0xd30517430185c697,0x1d62419014a624f4,0x9b902951724014a2,0xb4d72419d3051721,0x2460b05172430169,0x6514972094301fa7,0x820943017e982fb4,0x1399b72463058a9,0x16209460154d7243,0x6351a90a82095930,0x90a8241d59301624,0x605149c982460514,0x1739724793057724,0x20930199aa72ba30,0x5180a84793018697,0x9720943019b72463,0x429d05162630169c,0xbc172460d305172,0x72470d30517243ab,0x139fa72439d3051,579]
set_option maxHeartbeats 0 in
theorem stop_I7x3 : LevelN true stop_T 7 stop_D7x3 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 480 [0xfa4faac99faac4fa,0x27dfa4fa3ffdfa79,0x91291bdd29fa4fa4,0x35bb8e3291ea1812,0xb37d302972900e30,0x391b3920e310e031,0x730e07009390390,0x75707074a010e74a,0x129129c8e7074a70,0xb02291ea1eb29129,0x9192020219202024,0x9d8e19091909190,0x57d47d56d190190,0xa267d40e19e9b919,0x80910d2092092ba3,0x1515151092092409,0x9849871571091515,0x9539b9050e808084,0x7d87de5d05d877db,0x769706949692a7d9,0x9009009707069769,0x9019390090090190,0x93a590bc19501901,0x195b7d05050951d1,0xd51545d193a590bc,0x7df1d56d695091c7,0xe15609160e5156d,0xe561f7d660de7d54,0x28d5918d54d08de8,0x5958d48d08d6a38d,0x919791968d5908d8,0x9197919791979997,0x79197919791971d9,0x996d470e470e4545,0x7dd90970d0964547,0x9fa80d09d909d971,0x70dd909e909d99ad,0x980ed9388d78d09,0xd9a39d99ad9809d9,0x8298298298502d98,0x4d82982988980829,0x6074a70298298298,0x7a8d49f5d768b707,0x90b909b50305078b,0xb8d3232bb232b90b,0x1a11a11ac92c921a,0x11a1b9a0e1f8e90e,0x211a11a11a11a11a,0x1eb2124c1ea12c8d,0x98a18a109121ea2,9050273]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x4 : List (List Nat) := decS stop_W 32 [0x9301396246305878,0x16962096301c9725,0x2430169a4d725930,0x2918726051f9c97,0x962460518f980943,0x2cb4635172ca431d,0xab017241905149d7,0x827b430189720943,0x5149720943029149,0x8209436a01726590,0x2951872430518db,0x430162ca46316419,0x620946301a982e2d,0x331d1d96259301da,0x917724651e949724,0x7209307496209302,0x1739e98241905149,0x824301839f982430,0x51a9f98209463018,0x246593295182460]
set_option maxHeartbeats 0 in
theorem stop_I7x4 : LevelN true stop_T 7 stop_D7x4 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 544 [0x794f0d6a38d49539,0x794522d02dd1d12d,0x9e1893c89189632d,0xb0e16142d689bc60,0x2a3c897e6d893c2a,0xec0e06ed7893c2a6,0x53ad8df7d6053ad0,0x8d03a8b03a0603a0,0x2d4a0e0e3a8b3a4e,0x4a89cc89289245d4,0x4a624acc4a6ccf8d,0x61620624a2626262,0x4f94341010161601,0xd4293929419d09d3,0x29d564362df94352,0x61d41d72d4ed7e94,0xe6009390939d6060,0x3636319e59d49df0,0xe2916311e5601e36,0x1b914a014a10129,0x2434242469d20101,0x21e2324243419424,0x2379d23219323219,0x889d82d395a2b253,0x1515151515192d39,0x3a315b951b915b5d,0x9d33a3a9d99dfb3,0x38933a43a531e3a5,0xd9e9d9b9313fb33a,0x49b434bed41ed9e9,0x7d49b61e49b751e3,0x6430e1b4e9343433,0x9b9d60910971e95d,0x81e6c9d60609c9d0,0x91e61c9d1fd6d9d,0x1ea1e17989139891,0x9d0190900979079b,0x7a1009d8d809809e,0xf9d17a1f9d1f9d1,0xa10c1e101a2d015c,0x62a17a17ab925d7,0xd1eb97a17a17a101,0x57d1e91390090090,0x9eb2d1e9161091e9,0x9a9594901e9c2d13,0x29a984d294929a96,0x591ad0ada952d82d,0x9d2da949a919a919,0xf9e2d5f910d90d52,0x9f95f2d5982df919,0x91e1e019b19b1f91,0xa6d1b989d12ad9bb,0x98a1a98aa98aa98a,0xa79a899a8939f1ea,0x93ed3a8093ad72d9,0x9849862d12d0983,0xa04ad03d6509395a,0xa713d06707595ad4,740]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x5 : List (List Nat) := decS stop_W 32 [0x21d9b724190519b7,0x98219b9051624051,0x51821d7240b3051e,0x6c62430105d64029,0x972430115d624301,0x5ea25d7234d4351d,0x41902951e0d72430,0x515b724305159d7,0x9724305169d72593,0x57890a7224d30578,0x9d724305179d7230,0x82d3058772430518,0x5170a82305870a72,0x782630517c982630,0x4d305178247a3051,0x8c98259305187247,0x24305f2d17263051,0x30518824305199d7,0xa724630150d7242b,0x24635a162463014]
set_option maxHeartbeats 0 in
theorem stop_I7x5 : LevelN true stop_T 7 stop_D7x5 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 436 [0x907297297ba29029,0x7ba2902972902972,0xa290297290729729,0xe59e49ea0d1a0d04,0x2e69e22e4aa0d112,0xa514a189e079e103,0x9c935949699e4a04,0x9e95a357d1359495,0x42942e3290929e92,0x9890a9e606434309,0x939068939f1e689c,0x52eded893937936c,0xfd389798972e362e,0x3982e03903903894,0x51010151a151390,0x98385b9e83849838,0x97e9297839938389,0xac8d7297429720e2,0x23c9e3c9eb0c932,0x6926924141692025,0x949a9569a92692f9,0x9a96a6949a949a9f,0x51b915151a96aa94,0x4959149161491b91,0x9794921591591591,0xa9f9eed449244929,0x8da949a99a49a949,0xa5095a902d99a944,0x69619f1d6a549566,0xd496a51601050950,0x929b942904966ae7,0x94b9429029f9848f,0x89292e5202a28922,0x74b0d7f6df8d2e6d,0x796ad4997db0da2e,0x3d96fd37947ada8d,0xe3d9e31aea1aeb1a,0x99ab9432953529b2,0x901934b0d9a349ab,0x3a3903900900903,0x907070c2e70739bc,0x9742d07370707070,0x68ad09109d2e85d3,0xad39339639193909,0xfd39103e6f2ee2e9,2]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x6 : List (List Nat) := decS stop_W 32 [0xa169997246301eb7,0xd72632951c974308,0x3051b9d7243051a9,0xc9d724193014a724,0x243051d9d7243051,0x5151d72460d0516,0x5d74793029517243,0x8244c30162430512,0x51a972094301e9f9,0x182593510a625930,0x35142d7247a59305,0x724305111d998246,0x30519a7243051e9d,0xad7243051f9d724,0x2430511ad7243051,0xd1d1624305ea897,0x174302918397243,0x7a3051a9820947a3,0x305172462b051724,0x2435d30517242ad]
set_option maxHeartbeats 0 in
theorem stop_I7x6 : LevelN true stop_T 7 stop_D7x6 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 452 [0x9009390193a0090,0x3fa395c03a390390,0x3fa3fa3634b359fa,0xe7607ad713e070fa,0x829829829878b713,0x9829829829829829,0x98298298298290a2,0x2982982982982982,0x979ed39739705b70,0xb707397071b707d2,0xa8739723e0c4d71,0x697969680a80a868,0xb0796979569795ba,0xea818ea84c830309,0x7aad1b9818b98eb8,0x9717aad58de97aad,0x72abad79a7119d70,0x92932949293297e9,0x82982982982923dc,0x1989293299929829,0xe4596e9e19893893,0x20a20a20a33d80f9,0xa89689689620a20a,0x43d2aaacad089aa5,0xa0aa595aaa0aa590,0x353531953535393a,0x9290296424e92305,0xb829059295929598,0x3b7b87b8ba7b8697,0x27b3b833e3b7b8c9,0x985832321a321a23,0x8386986983879857,0x269269269ba69383,0xe10ae49049269269,0x49179063e4953e43,0x8a32909294917909,0x39297292a3290929,0x8943294321d8a38a,0x93ba7db90ab9434,0xaa60aa6903daa63b,0xaa0aa0aa0aa0aaba,0x21929aa2aadc0aa0,0x922922922922924c,0x6202026202bb2022,8866]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x7 : List (List Nat) := decS stop_W 32 [0x3d0517243ad30517,0x5172cb3051772430,0x79305145d8246790,0xd824793051a1d824,0xa305188246305113,0x1f972435a1d96467,0x24630123d7209460,0x51f9724632951a98,0x2460b2d1f9724629,0x57491a724333d016,0x4982ca4301497230,0x515c2c82cb43051,0x898305183c1a7243,0x3ab01397241b3057,0x7498242b05189724,0x43512c9c72430295,0x5187479305181a82,0x62ca4301997242b0,0x46305ea724ad4301,0x52a727a3051c972,9315]
set_option maxHeartbeats 0 in
theorem stop_I7x7 : LevelN true stop_T 7 stop_D7x7 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 432 [0x59059059c959c959,0x4094dad42a454595,0x9542a452a4094dad,0x9a9ead49a949a964,0xe9a959d99a999a94,0x4d173e38d83e173e,0xde998d1fade93adb,0x9192e51e915101ba,0xa93ed99a51590bde,0x1dd9579a51599a19,0x6d29a7de97485a8a,0x339341bde9294098,0x939303090092bd39,0x1901965b1901961,0x901901901933d06,0x737070709704b707,0x987d70a7e97a2d0,0x76061d707665d73b,0x6c96c95656567070,0x1ae19319f96b96b9,0x2559495949f94959,0x53d5964930d59559,0x6091091091091091,0x2fed991a3e0995d1,0xd49d994999ead525,0xb5a49252792ba09d,0x2ae6932b23bd74d2,0x9692a698a69b3e8a,0x9690698a38a691ac,0x9c969c969c969c94,0x4854c90690c96906,0x3d49592ad82df949,0x98095838380fd386,0xa49ab943484bd58d,0x4b0d349943434349,0x3943943943943943,0x393393f9393c3e41,0x96a5d3e606aba0ea,0x306a06a30ba6a606,0x8a4b94b943e3e06a,0xb90b94b94b9404ea,0x496a53ae606aec0,0xa0ecd0e0ec6a600a,0x45bd06a0b06a0606,0xf3e6a0b6a]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x8 : List (List Nat) := decS stop_W 32 [0x7930172463295178,0xa820946329172094,0x51a9c98243051a90,0x982463051ea82430,0x512a82e1d63051c,0x77219b9305172463,0x43152dd964302958,0x179974305155d62,0x9743018696b72093,0x943087720943078,0x8697430169899972,0x72463152d6436a01,0x436a0577243ab057,0x396243031d17e982,0x4ba3139d97265931,0x91a8246593016982,0x7b46301743051899,0x7e9843015b699972,0x43015c3972430cc1,0x303b176305871a62,2]
set_option maxHeartbeats 0 in
theorem stop_I7x8 : LevelN true stop_T 7 stop_D7x8 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 556 [0xd622d63d7e907ba0,0xad3918d5395e1dd2,0x9d3904e3aba3aba3,0x5395ea93e53955a1,0xd2d92d390939539,0x903903903903962d,0x3a3914e05ad3933,0xa80aea503d098539,0x8d0aea0a503d0980,0xd65c95ba683d73dd,0xe24e656ba65858c7,0x467076aa6466bd34,0x605c955b07947797,0x6c0e0860a585860e,0x94ae189180c10c05,0xc10c5ae1b944e18,0xca16ae0c010c10c1,0xa49469e9ca494ca4,0xdcaf9458d7bdca4c,0x390090ca22d4952,0x5a595a0919095009,0xd29595091909559,0x9592959295929091,0x195993d295929592,0x99ca4bca09295929,0xca89878ca8ca8ca8,0x2a3d02020250202,0x798a3d8587920202,0x98798798798599d8,0x9798497987987947,0x1b3d1c11c1497984,0xcb3d1c119611c11c,0xbdfb8bdd991d1c11,0xd3d9fb8bdd9fbd98,0x9bd54ed927d1d966,0x4d98941ed954e4d9,0x92a09396392a39d9,0x69d8a42392a63963,0x64eadd4242424242,0x9d99d64e6a74e06a,0x4e6a7bd00d6a00da,0x400d6a74e00d6a08,0x7a6a94a9ea4a94a9,0x61917afc67ae17a1,0xab5d3c7af2e17c3d,0x94e3c7a77aabd2a7,0xaa4e77a674a77a2a,0x7a390b1e7a07a07,0x7cc76d3d4a64a67a,0x4b5a1c5a5951964a,0x19098098bbd19e3d,0xe193193393193cbd,0xabb9e9319319eae0,0xbe9b9abdbdab3dbd,0x8aa98aa98aabdbda,0x98ae1999a94a9080,0x9ba2a19995a99199,0xd49f949f94919991,0x8c6dca49e949e994,0x49530d868d4bd5ca,0x919f9195ca32d599,0x52e19fbdf919ebdf,105104]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x9 : List (List Nat) := decS stop_W 32 [0x3b1aa64301769997,0x3974301869fa7230,0x241b3057724ba631,0x700d7241b30511a8,0x172430579c724305,0x93051ac82435ad05,0xa974301869f97247,0x24305811d7243058,0x9419016243058bb7,0x9970943029199720,0x593510a74301696b,0x1397265932951726,0x2431c016972431c0,0x394972430540d897,0x8243076949724307,0x93051782436a0587,0xa82492d305178241,0x9051882492d3051a,0x4a62463150d62467,0x24301e96ad724631]
set_option maxHeartbeats 0 in
theorem stop_I7x9 : LevelN true stop_T 7 stop_D7x9 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 436 [0x9095920d09590959,0x9590959ac0959ac5,0x65991d095931590,0x80996d791962e089,0xb4e0980983cdd8e9,0xb809880d09876d78,0xa07a0b39a1e0b190,0xb7a0b7a0b397a0b7,0xd3bd0cd506d3bd50,0x1cd5456a56956a26,0x1cd2b92ea2cb1c4e,0xa2c22c6a22c792ea,0x6a2322c6a290d2c6,0x47242c0d46a4290e,0xa397474749944947,0xa8099ad4e9a17d81,0x89ad4e9a89a89a89,0xa2e92e9241de4d9a,0x2cd2d6d8283eb922,0x492c92a24924935d,0x9a29a89244929979,0x255d29d9a29a892,0x5e031ad0f4e29e4e,0x3943943943039ae0,0xb1ab433943943929,0xb1ab16ab4bab591a,0x6501e6565fc6ab1a,0x43d0b2a56196192a,0xec3d74a3cd713d2a,0xa713d76713d74a15,0xe06935e6925e7074,0xa4b1969196955e45,0x2021920204b20195,0xa096202c4e020219,0x75d096198a196096,0x9209619681db1d19,0x92092a6d0920d20,0xd98ad92092992c1d,0xc6d28a29bd4cd8a8,0x9b49c98e9c9e9ba0,0x91a1a9080ad082ad,0x1a6c1a1a9c8d81aa,0xcd88d5cd8e98e96c,0x396ba093961965a6,0xa0939639aae39fc6,0x39c3d6391b39639b,0x434343437cd43434,267075]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x10 : List (List Nat) := decS stop_W 32 [0x518d982094601497,0x82431d950d62fb43,0xd305182467a3510a,0x2419b93051824635,0x1d89724305789998,0x72430578b7243059,0x51e9aa8246e3d051,0xb726593051882463,0x4305891d72430588,0x7a30182464c30172,0x246305140d820946,0xad3051724307ad16,0x17241930519a8248,0x430d30172439ad05,0x88247930510a8209,0xa463017479302951,0x14a7243d4630172c,0x47a30123d7246329,0x172d0d43051f3d82,0x605101d724aad305,0x24651490a724]
set_option maxHeartbeats 0 in
theorem stop_I7x10 : LevelN true stop_T 7 stop_D7x10 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 428 [0xe2d5e9d390950505,0xd5c2d92d09d5d509,0xd6bbbd0950965ef7,0x900903903903908c,0x4a643d3ba11e5933,0x8104a704abae070,0xcae0c0100c0175e,0x21e3d91d93d4259,0xd082502850212121,0x51615161508089c,0x503917915165161,0x8dae85eb985b9f3d,0x493cdacd25d8abd5,0x838c9383858321bd,0x4994c9454998bcd3,0x9093a865e1979499,0xa14e1909193a95e1,0x93aeae193193a193,0x3a393a33aa5ee8d1,0x3a39a5e4cad39193,0x4d29c98c950c95b0,0x989398939050868a,0x2121011912139893,0xb929e9b9e9202119,0x464bb4747c5eb5e8,0x1ddd535305353567,0xd48d9afae19a5139,0x9e95ad99a5b0d98,0x109d5e16010d96cd,0x61010101d9d16010,0x1391401d9d1e5e01,0x15b010906e16f5e0,0xa015b116e0aa1010,0x11d70c2e707aa0a,0x703971bccd73907,0xa64d29aabbaa71b7,0xaa29aa3aa29aa29a,0x1931931958a8aa29,0x19c91931926e193,0x91550d1b95101513,0x5349d650965b951b,0x6d7d6d7d04d5b7d3,101]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x11 : List (List Nat) := decS stop_W 32 [0xbad16246051491a8,0x882463517e982430,0x6051bb7209479301,0x9a72e1d463051824,0x1905151d72419051,0x189720941b301724,0x7430169fa6241905,0x1905177246295149,0x18b72ca4301e9724,0x972430cad1624605,0x453d05162605149c,0x82c6972635170a72,0x9747930511a74301,0x1869d97430183c6,0xf1d62094631e9743,0x1902951997219051,0x18972430d051f974,0x3057891a72430d2d,0xb189724305a18972,0x24305a17724303]
set_option maxHeartbeats 0 in
theorem stop_I7x11 : LevelN true stop_T 7 stop_D7x11 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 508 [0xe967d56091a4d575,0x919391939339653d,0x1361319391939193,0xd395a3914db2d1e9,0x529d6565650942dc,0xd65d6ecd6ecd6ecd,0x734e076aa6ea65fc,0xbc96795a75756bd6,0x3b0be00dd69c9693,0x46e36e3b69c969c9,0x19b156e12e7be4e,0x9bb92be1be101ba1,0xcb0cd51b9f4e166e,0x55a25acb5256953a,0xc969ba6906921ecb,0xc969c969c969c969,0x4e909c90690c9690,0xd09b4e0940980d1,0x47d7097397091482,0x7097397d0d63d79c,0xdd01dd07679c92d,0x6e9b029e9293bec9,0x1dd1ad01dd042906,0x34343434342976e0,0x91a697cd41343434,0x6901a6924d301a6,0x93193f91931a691a,0x696e186e60d14be1,0xd160db960d160d15,0x490490490b91b9c5,0xdda19da09da35be0,0xd6ada04d19da1959,0xa919da19da19da02,0xd9caa6edfdcad9ca,0x99acaa6e76dd9ca,0xa70d68d59a5edd9a,0xdd8999a59a5a0bd9,0x489982dd82dd9982,0xd998d98d98484848,0x9ca09ca5ad9ca3d,0x93ca09ca09cabcd,0x93a3393a39ca09ca,0x3af3d14dc2d393a3,0x4a0391393a33d39,0x8b08b08b6bec956e,0x37437c4d37e978b0,0xb1310507be035057,0x1212121b8d21321b,0xe3d2021cd020f902,0x3e313155e0149131,0x96913131f916d31b,0x93a693a693a693af,0x999693a3ebd06936,0x9991996991990997,0x799907975d16d997,0x790a92bd8ad]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x12 : List (List Nat) := decS stop_W 32 [0x3b18724301739998,0x397246139f962430,0x43018b697243018b,0x16972430d3013972,0x7b43014972430d30,0x1db7209301e9aa72,0x9647930169624305,0x3029517998430876,0x1a9397436a295164,0x9724301a96972430,0x1b301697241b3013,0x17d9720963017724,0x72096301aa720930,0x93139724305a1dad,0x724ba63013982465,0x3019c7209430100d,0x24305181dd982094,0x865d84305181d997,0x2094301a97243051,0x901d7243016900d7,2371603]
set_option maxHeartbeats 0 in
theorem stop_I7x12 : LevelN true stop_T 7 stop_D7x12 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 520 [0x9098a18a398a398a,0x98380904e83868a3,0x83872e38383fbd83,0x9ad65b6396ba50d6,0xd6093972d60974ad,0xa691a0693069674d,0xa301a691a691a691,0x2b22b22b22b224d1,0x922bbcd22b22b2,0xe0dc90c90e0d0c93,0xbe3038be30303c90,0x8398398098098309,0x9439839839bbd819,0x6c896c06c46c46c2,0x11a11a11a11a1f3d,0x931e1abe84e1a11a,0xd0970d09b6eb91b,0x19a1fa1fad28d097,0x9919a1fae4d80d09,0x990999ac99f999ac,0x28d78d09ca89bdca,0xd1d093dd990920d8,0x742959434d9909ca,0x6ec6e7bdbbe29629,0x2aafd2a09dc6e2ad,0x6e2a442e1a51ec94,0xe09d5e0a09c941ab,0x5a0aea0a89090ae6,0x923bd6d090a4b0a,0x1092cd2092092092,0xa1ba12a106d69169,0xcbecb11a11a11a11,0xb9dbeb926dcbb9cb,0x90ed5b9eab92b9cb,0xd44de2d544d0954,0xdd2d09195a912d59,0x9290919a9095a914,0x9cd5a95a9091929a,0x9a95a95a95a95a9,0xef3d0605050505a9,0x29f6e29089095ef6,0x1f97917917910cbd,0x65b7a67a1f979179,0x7a67ae2efc81e619,0xa67a4a4dd7a3c7a0,0x11967a67a607e4a7,0x197911939119010,0x2192ea252ea25252,0x19a0e232123a590d,0xb59323c0d2193232,0x4394595596b01926,0xd9495ad97595a459,0x89809880eebed95a,0x8098098098092808,0xa2b95dd24c24b209,0xbe1b92125dd17e2e,0x50d1615a4b1616f]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x13 : List (List Nat) := decS stop_W 32 [0xcc17243016901d7,0x2d74630186972463,0x16962d724301396,0xa743020d51997243,0x6a01839823057490,0x9d96dc4305187243,0x4305110d99724613,0x55d7209430189998,0x72305873c7243051,0x18396b82093017e9,0xa720943018b72430,0xa6301da824301a9d,0x5172463a2d01724b,0x332d0519972dc463,0x173972431739d974,0x82308a176972308a,0x839d972479301839,0x974308a186972431,0x199f0d624318b39d,0x8972431c0bc17430,0x24333d01]
set_option maxHeartbeats 0 in
theorem stop_I7x13 : LevelN true stop_T 7 stop_D7x13 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 459 [0x262ba5dd26227e62,0x3901956b926227e6,0x1939039019019019,0xd1b091b091b09390,0x9d95ad95afad0988,0x93d1d2cde5d09e90,0x89acd41d09309da0,0x37a38999a8ddaf8d,0x92fa3fa3fa37a37a,0x9656565935935965,0x4956456a5ead656f,0x5a3fb804df1d6496,0x94929499a49735a3,0x9298cd6ddf929492,0x2a302a302a24d07,0x2959295935902a03,0x5a39259329592939,0x90921c93d5a31932,0x9209420924240921,0x9420924240921920,0xdd8a454d95f9454f,0xc0d29a929a929d93,0xa949a929a929a949,0xf2d29a950e79a919,0x998a3070749a914d,0xd82b82b82b82b837,0x906e0a092b82b9c,0xa40d0a19090a37e,0xa1905d090ab90a5a,0x501979719397070a,0x3903901939050390,0xb70b60b6dd763905,0x5955915910b70b70,0x6b196b5915939591,0xd09053e6b1906b19,0x6b196b196b196b2b,0xa963e19a96b1901d,0x19a919a99919a999,0x92099019a919a999,0x2034d21902192029,0x39d0935cd3970919,0x9301d09196b19093,0x3fa39934b3fa6b30,0x1a69fa3fa334dfa8,0xa691a691a306924d,0x5fd39301a691a691,0x47e2026093909396,0x69021ac920257e02,0x967e2692692692f9,38]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x14 : List (List Nat) := decS stop_W 32 [0x30139724638a1397,0x72472d3013972459,0xd301697245930169,0x97243013c3972472,0x301f0d7430291399,0xc1724193017c7246,0x627b30176241b30b,0xb463518827b301aa,0x1e0d7263139c962f,0x8243ead016209430,0x7991a7243517e9d9,0x72430139b3d73051,0x14d05172441d6301,0xf972419b90517246,0x9029519a82419051,0x18824605a9497241,0x19301397436a0295,0x9f97209659301724,0x41d659301724651e,0x749724313989d972,148997]
set_option maxHeartbeats 0 in
theorem stop_I7x14 : LevelN true stop_T 7 stop_D7x14 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 510 [0x37a37a32a635b37a,0x67a37a3c7a37a67a,0x8977ebce5e05b890,0x7890890602a89019,0x911911910890895a,0x1912a19119161311,0x51d24a024a201191,0x2192020260262020,0xfa4afa3fa3fa3fa3,0x987e8a89990ce8a3,0x98a898a898a898a8,0x371313931398a199,0x900932ce1ce00901,0x51d0d3d093090300,0x291b5e391391bb13,0x3944e01391391391,0x11a1cb1cb174dcb1,0x919f91911a11a11a,0x97c82e197c1979df,0x7798919cbd0897c1,0xa62a66dd59a399a5,0xb0a6ad2ac5d03e62,0x92942a68b62a60a8,0x894394894ea43943,0x9893989398943294,0x92959a9ba01aa93,0x959295930d295929,0x1793ce291959e3d2,0x579179179179189,0x9050193903903905,0x101016149163903,0xd0dde901e910101,0xe04a0a0d076e4cea,0xe4ac90e95ce04a05,0xaed2914ac907ce6c,0x101b910101ba101,0xb61e729769729701,0x9da5d1513b7b00e3,0xfb343d9b9b7d1b9e,0x391015b1012345a4,0x91011b129133e391,0xa5193997e0139013,0x193a5adfc193a193,0x93a1903a194a193a,0x3d193a4a3acad5c1,0xe916161e9fcd161d,0x3a193a5191e933d1,0xa193a193a15efc19,0x7e5c193a1903a194,0x91697dd193a4a3aa,0x6916916916916916,0x1db1d19549fdd501,0x4df1dc1de2dd4d8,0x53de7db2d63d]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x15 : List (List Nat) := decS stop_W 32 [0x4605172659301697,0x24ba30139898204d,0x30172094301e9498,0x2459301da7209419,0x5122d72659051f97,0x9720930789626590,0x793058782ca43018,0x8699c72093087624,0xc724c1d305174301,0x75d0518843295182,0x872485d305188243,0x4305a1f972ca4301,0x51c982419013962,0xa84303d05162ba63,0x517d90a726305171,0x1882436a0515c823,0x630510c8209436a0,0x181a8230518c9724,0xa724630ec1746305,0x9302951725930510,37]
set_option maxHeartbeats 0 in
theorem stop_I7x15 : LevelN true stop_T 7 stop_D7x15 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 504 [0xaa2d77dd4ac3d74a,0xcc767acd89727cc4,0x50bc90bc957674a7,0x91490be90b50b50b,0x1939525271d315a7,0x89889d2939c2df2d,0x89075e3900ad898,0xb7a07a39039898ce,0xa7a07ab7e5c16e05,0x7a07a5ab97a607a2,0x919c9b9dcc95c950,0x95b95b919c954ddc,0x5b9594e0dcb9505c,0xcd2b2f9249205b90,0xc0d267ef92b90d20,0x3d4924924924969d,0xbdf952b44d2b2f9a,0xf993d25f944d22be,0x145e49149149179d,0x9c7e49149143135e,0xbd78ddcd58a5498d,0x3df95a95495497c4,0x8a9d4cda9497cf9a,0x10d818ddcd5a9c0d,0xcfbdf95a912d5f95,0xb3d298f97cf952d7,0xe9d7e8d9838f9298,0x9ce8298138b3d298,0xfd292a29303c9030,0xac94ace29d929d9e,0x89985b92ffd5a89b,0x4943914314494995,0x39db9d44943987e4,0x161616161e7e7943,0xbce069ad16161616,0x1b029c92936e01b,0x1965f3e1b22e01b,0xd092a09579756701,0x59609cce52a509da,0x19632d253d49196,0x3a95a909a95a9e1d,0x385a4cd327d5a801,0xdf4df7e5a05fb35a,0x402a4994a2e85e5e,0x4994994999a49ab9,0xd52e90bd2da09579,0x139da5e9da4bda32,0x913915b13910937e,0xeb7e1391399fd313,0xdb5db64d39140dc1,0xbdc5bcdb89dbe3e5,0x5db56db89db5db5d,0xa07f6d0705db65db,0x707574a74a042d74,519536]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x16 : List (List Nat) := decS stop_W 32 [0x513a82593051c97,0x824630513a826593,0xfadc97265930511a,0x7262b051c9726305,0xb051997242b0518c,0x9b724305195d7242,0xb93029517243014a,0x6949724601394972,0x8242b05149724601,0x7990a82430517e0d,0x9746329518723051,0x518c3d84329518d,0xeb723051a9c97243,0xdc4351d9726301c9,0x29518231c0578972,0x2453d30517240b30,0x51882460d305188,0x43029589b72470d3,0x5187243a3d05188,0x7240bd30517464d3,0x246315b39]
set_option maxHeartbeats 0 in
theorem stop_I7x16 : LevelN true stop_T 7 stop_D7x16 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 495 [0x5055c01905bd5050,0xea56056bdb9050dc,0x50b02a02a5050190,0x759619767dd194b9,0x8e25ed1e19a4e59,0x901970195918e44a,0xe02e5a1907e75975,0x1976d3d195944a08,0xa64a6196596596,0x28e028e0a600a50a,0xa0b0a40b00a00a0,0x491614938e16dc16,0x1991ba199b916161,0x99199199b9146d99,0x434348c4348c48c1,0x129bb296294c9346,0x2912962912916296,0x9f92972972949296,0x78dd29072902972,0x4a023e74a078fd07,0xe707074a707574a7,0xed1091091ba109dc,0x17ab1d091091091c,0x979c709709709716,0x5767c1d097099c70,0x1615151515146d51,0x294295949f945949,0x6cd2ad0de9641949,0xd7d0dd92ad9bade9,0xd1b22d87dd0de9d0,0xdae962d15d1b09cc,0xca7ad3cd61de93e9,0x9cae9cae9cab2ed9,0x957854d94ca09cae,0xe58e73d48e0a50a9,0x483d0a73d0a83d38,0x3d0a97d83d0ab90a,0xece0e8d3a060f5d7,0x8e96e65c3a78e68e,0xa48b03a03a0493a5,0x69676768cd73a8b3,0x8e269269f9692692,0x75a759e1e88e5a68,0x31999195a747d659,0x2939919319319319,0xab929bfd7b297bb9,0x47478dd47d7e2921,0xa9a5a899a7d99a27,0x929829889298e925,0x930de3fcee92298f,0xe0d302a0c9eb0ebc,0xe0d302a01de0e0d0,10800]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x17 : List (List Nat) := decS stop_W 32 [0x305172430189a5d7,0x7242bd30517241bd,0x631739724305ea49,0x83972485d0518724,0x2444d139d9624631,0x593051724303bd16,0xc624630514bd827a,0x2b5d305162419017,0x518c72479051fa7,0xbd724305113d7243,0x430516bd72430515,0x295a1624b430162,0xbd72630512ac9843,0x28bd305162430517,0xd19b7242b05195d7,0xd72b93051624309b,0x191de982193051f1,0x72308a5789724305,0x51fa1a724abd3051,0x24635184d7430]
set_option maxHeartbeats 0 in
theorem stop_I7x17 : LevelN true stop_T 7 stop_D7x17 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 445 [0x157e202120147e12,0x2a4241a41a4b9412,0x84242424244c4bb4,0xd686862836d58586,0xd09da190943edac7,0xa50d19da0919da8a,0xd19da19da19da19d,0xda019f0dda6ada81,0x94994da19da192de,0x99499499845c940c,0x90939b9d7fd39794,0x9f7e2aa1db4d5cd3,0xd77d09390919da1,0xadabd72d3930939f,0x939009009da86d6,0xd0aaa83893893890,0xdaa4aaaa7e2aaa1b,0x4aaa4aaa43d2aa2,0x190b719719018eaa,0x6e30ba00b1926e0b,0x19332e03029c9294,0x12192a17e192a195,0x612180d2121212e9,0x61515b9151651491,0x3d29ba29ba23d291,0x82981a2922942292,0x2baeb24921a29829,0x7e49025a49223dc9,0xf5e6e7e79a3e496c,0x7cd790796f0e091e,0x11d3069169393c3e,0xa5160165668e0a0,0x6496a4948e86e649,0x97297bb294c29649,0xa192a19519229722,0x1613de491194a194,0x616161618c616149,0x972729729729ba29,0x4a194a97e1951922,0xe8c18ceb10194a19,0x978c0101491491c5,0x6926949694907594,0x4c2195a4269269f9,0x5240942542424242,0x319363425a430d52,0x19319319319519]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x18 : List (List Nat) := decS stop_W 21 [0xa5877246305181d8,0x872460d051872308,0x43bbd051747a3051,0x4ad9643029184a72,0xb17246305a172431,0x24305ea8c7246303,0x1cbd724305ea997,0x820b30511a7243ab,0x1da497243057e949,0x9724631a93972460,0x51ea998263052ac,0xd7243051bbe98243,0x3051ebd7243051db,36]
set_option maxHeartbeats 0 in
theorem stop_I7x18 : LevelN true stop_T 7 stop_D7x18 := levelStep_fast (nl := 387) (nx := stop_X6) (decH stop_P7 331 [0x9da59da19c9da019,0xa9da59e1dda19da5,0x6d34da9f9a95a985,0xd32327b27bb9232b,0x29f929e9297292cf,0x29e9429f929429e9,0x94294b3295232324,0x98dd297d6e329092,0xcd4290937d07d343,0x133909390390393c,0x119139109e6e1393,0x1d39131313139139,0xdb0e77e13913911,0x8098d5d193fd3914,0x3019300900901909,0x8ba85ba868301930,0x94d3e68686236d86,0x3434643434343424,0x2424242b8d4bb694,0x6495949591949424,0x949f94594de67d59,0x91091091b2df2d5,0xb961d4d091091091,0x90ad2e0971e0a09,0x1d0a00a19090090a,0x977d0aa5d090a3ba,0x78e00a3b4ad090a0,0x6aec24e05bd6a06,0xc6a60496a6de5de6,0x6a40b06a06a0ec0e,0x6434324924946a0b,0x9636ba696fcd8625,0x2928962626966966,0x2689262292]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7 : List (List Nat) := ((((stop_D7x0 ++ stop_D7x1) ++ (stop_D7x2 ++ stop_D7x3)) ++ ((stop_D7x4 ++ stop_D7x5) ++ (stop_D7x6 ++ (stop_D7x7 ++ stop_D7x8)))) ++ (((stop_D7x9 ++ stop_D7x10) ++ (stop_D7x11 ++ (stop_D7x12 ++ stop_D7x13))) ++ ((stop_D7x14 ++ stop_D7x15) ++ (stop_D7x16 ++ (stop_D7x17 ++ stop_D7x18)))))
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x0 stop_I7x1) (LevelN_append stop_I7x2 stop_I7x3)) (LevelN_append (LevelN_append stop_I7x4 stop_I7x5) (LevelN_append stop_I7x6 (LevelN_append stop_I7x7 stop_I7x8)))) (LevelN_append (LevelN_append (LevelN_append stop_I7x9 stop_I7x10) (LevelN_append stop_I7x11 (LevelN_append stop_I7x12 stop_I7x13))) (LevelN_append (LevelN_append stop_I7x14 stop_I7x15) (LevelN_append stop_I7x16 (LevelN_append stop_I7x17 stop_I7x18)))))
def stop_X7 := toC16 stop_D7
set_option maxHeartbeats 0 in
theorem stop_N7 : 597 = stop_D7.length := by decide +kernel
def stop_P8 : List (List Nat) := [[0,1,2,14,5,4,10,7,19,22,21,24,8,3,9,12],[16,27,15,25,13,32,43,28,11,29,26,34,30,23,64,59],[17,56,76,36,42,66,44,39,87,68,6,40,67,41,72,51],[37,33,75,63,86,89,107,73,97,58,91,81,95,55,46,158],[35,92,128,62,18,20,118,54,94,117,45,127,232,99,148,473],[468,677,110,31,47,250,546,279,537,718,826,299,323,778,714,660],[356,667,379,666,668,614,697,69,707,602,354,384,809,187,547,661],[441,442,764,85,137,574,834,569,570,139,100,109,131,499,517,404],[508,648,562,405,563,731,674,841,491,735,403,824,829,691,692,220],[734,368,659,543,531,632,538,754,717,760,706,555,249,369,439,294],[428,313,423,815,804,716,445,138,425,572,393,775,305,776,679,520],[636,357,712,365,603,615,604,683,386,510,521,556,482,486,573,115],[90,535,578,524,533,540,779,812,618,429,811,813,174,432,762,339],[274,459,444,427,455,431,371,606,582,627,728,453,302,488,303,557],[105,772,470,740,743,654,655,682,656,644,690,694,800,802,638,647],[670,626,695,550,795,83,380,333,334,622,338,409,780,387,189,316],[522,317,236,254,523,332,49,810,700,781,215,407,408,457,730,214],[358,287,288,170,485,103,755,197,559,560,613,320,260,565,616,295],[296,415,335,281,376,321,756,255,564,675,757,525,725,301,337,261],[265,501,624,495,792,149,759,272,689,276,629,159,340,108,678,782],[336,461,213,828,662,663,705,633,304,635,835,443,484,273,750,634],[306,539,541,637,836,326,402,673,544,140,652,612,653,545,643,412],[397,350,492,205,641,593,642,630,581,503,52,526,688,751,554,420],[518,355,724,842,394,366,620,372,736,472,483,324,256,587,575,460],[805,506,785,331,322,542,686,344,733,752,580,584,639,684,640,579],[585,823,268,840,551,650,665,651,511,289,671,672,267,552,462,600],[553,608,298,846,561,588,70,549,346,494,283,348,513,505,763,701],[362,703,293,512,433,382,385,702,704,341,449,720,426,498,430,264],[440,502,594,311,406,726,722,566,567,413,416,351,481,742,693,607],[370,568,595,741,749,596,398,388,266,617,458,583,530,401,732,558],[275,493,478,389,360,77,102,710,711,696,803,843,658,713,687,669],[744,623,646,625,361,424,827,280,434,247,248,479,359,285,436,437],[831,737,727,532,411,738,767,202,257,496,786,527,258,259,528,300],[367,681,270,509,454,282,38,676,685,400,309,363,487,410,783,598],[343,446,529,489,793,325,471,435,777,771,88,500,271,649,746,791],[833,211,392,534,497,98,391,395,709,698,536,328,381,383,373,799],[318,182,142,845,838,787,773,193,253,307,548,396,399,450,592,278],[463,590,447,818,448,451,601,104,212,345,745,657,418,161,160,467],[476,797,723,352,422,794,176,610,611,807,721,414,628,390,327,290],[162,191,262,806,312,808,798,377,825,310,353,156,789,830,747,292],[515,507,609,297,774,308,591,464,708,577,516,821,822,465,113,177],[664,814,729,739,765,466,314,715,329,330,315,319,605,269,758,284],[719,766,203,204,480,286,571,848,817,599,165,96,134,469,93,790],[263,748,801,788,621,419,190,699,490,796,631,597,761,417,342,586],[456,347,225,589,576,475,770,819,847,619,839,378,477,753,645,438],[154,504,277,364,291,768,816,844,784,769,514,474,374,680,519,832],[837,421,375,452,252,820,349]]
def stop_D8x0 : List (List Nat) := decS stop_W 32 [0x29518982431c0517,0x7824393d05172430,0xb308a51724302951,0x7497230516b0a72f,0x243051e949824305,0x66d5172308a5177,0x8982308a51aa7243,0x36a05188243ab051,0x71a724ba30139724,0xd74305181a723051,0x3a3d051724305122,0xd8243051b3d724,0x23051c9624305149,0x95199724332d0517,0x724305199aa84302,0x5176d7243051e0d,0x3d724305110d7243,0x4305186d7243051c,0x196d724305142d72,0x4305149d3d824305,2]
set_option maxHeartbeats 0 in
theorem stop_I8x0 : LevelN true stop_T 8 stop_D8x0 := levelStep_fast (nl := 597) (nx := stop_X7) (decH stop_P8 774 [0x30dd7ba72afcd717,0xffe7da7343073707,0x932933d297a29229,0x9229322932932932,0x22922909294c2902,0x29320298c291ddb9,0xd30a62a619636b92,0xf67b000f61362d,0x160609a06696da1,0xdd0ca09aca869801,0x9053d9aca043dca3,0x15dd4dd09a63d00,0xd9a09a073d9a0601,0xd1921926dd191283,0x7dd021911921927d,0x1812e9b93ae90303,0xb3da3d93d7e0dd0d,0xd1e3d4a43dd3dc3d,0x49149249149349f3,0x95b1498498dd0498,0x498491649eb49094,0x4d49804d495be3d8,0x9734d24d13109181,0xc9dd11954d44d710,0x901c901010212015,0x2920dbdd291add0a,0x4293429342942942,0x4294294092920d29,0x691acdd21adc1ab9,0xddd1a691a64d21a3,0xeddc1afdd64dedd,0x392ed1adc1ed091a,0xf1a64d1a4ed3ed,0x1ada1a091a391a12,0x9c9300f7989795ed,0x790979f0d74dec07,0xcb4d0a4d94dec84d,0x5901d7959793790e,0x5a6865a6ed609679,0x60a6d4d5af3dc4d6,0x6096f4d5a1e4d05a,0xbbc5ed6b687ed609,0xd6811dbc9ed8ed86,0x86b05d80ad4d68ae,0x12121ba212a21686,0xd5a9400f35121212,0x2a5ced53a969a9be,0x5da500f53535ced5,0x17a131baa912aa91,0xa4fa4181801da918,0xbf94f94ebf94f94f,0xf94f94f941600f49,0xed0b036019b94b94,0xbc919c9196796d,0xdfb1700f0100b303,0x800f0fb02a0ba0ee,0x321d80fedfb0fb01,0xd899b99929989838,0x31d0fd8999399983,0x9539991fd825d15d,0x395398b939283959,0x1391391391395391,0x53913935d3935d39,0x353935d39153945d,0x383d92ad9900f37b,0x83d93d9a00faa319,0x1dd93d999399941d,0x2d98b00f27b2835,0x2fd2155d20202082,0xd12792165d2122a2,0xfd122fd3fd2add9d,0x75d5215fd214fd14,0x50305da85d535056,0x535195196cc66fd,0x1010ba02a0105303,0xbac00f01010a9010,0x7fd1201d00f02a0,0xb20e00f0208fd202,0x5b202aa95d29fd25,0x8c492409fd2f00f2,0x91494498a498c449,0x4944944944914]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x1 : List (List Nat) := decS stop_W 32 [0x512c724305181d7,0x5a162430513c7243,0x9d9724303b162430,0x4308a5199824351e,0x6d5172430a6d5172,0x7243020d5172430b,0xc6d30517241b3051,0x9517209430149724,0x2430139497241902,0x3019972430169497,0x172430d305172094,0x3013999724e3d305,0x905162fb46351724,0xd620943016b7241,0x9824301da624301f,0x30152d624ba3051d,0x396b724605149724,0x7209430291724301,0x7a3051824301696b,582]
set_option maxHeartbeats 0 in
theorem stop_I8x1 : LevelN true stop_T 8 stop_D8x1 := levelStep_fast (nl := 597) (nx := stop_X7) (decH stop_P8 806 [0x10f67a6362a6196,0xfdafd75a60a65a67,0x33d06cfd5a65a6b,0x1202033d20ea110f,0x30d17a131ba712a7,0xd130ddfd717b30d1,0x920979210f30d130,0x7900effd0959efd0,0x590979c979598909,0xe7925930e220e10e,0x8950e7959a5d8940,0xe09760e092a9097,0x92a0e790e1980e77,0xb0e310f2b5d71970,0x821927c0e2727197,0x10f0c5d82028d0e2,0x4a594a2182510f24,0x9259214a194a265d,0x4a594ad5d24a24a8,0xa72aa974a24a25fd,0x121212127272727b,0x9e5d464610f26212,0x192192c97ed26ed1,0x92192192e5d710f2,0x9f0e9be0e219e5d1,0x34931e21e11e01e4,0x9294919b1493499b,0x4914913492949294,0xfe914919e919491,0x1f5d49dae9da4981,0xa70a70a70a741ecc,0x61d1010a70a76970,0xd109a3d15971d109,0x104d5916d70e0906,0xf61e20c251e09109,0xd971e200c690c910,0x2d92028202d981e2,0xf97af9b10f2a10f0,0x95991df90a81df93,0x6d93dffd91ef9ebf,0xaecf9690aec36d2,0xab1da1df90f90a59,0xbbf9bbf9c1dbbf90,0xbf9690a446db3df9,0x151d59259171d59b,0x45d66d56d1259559,0x58925dc0e5915159,0xb1ea1e8aa1ed1d59,0x2fa2fa2fad1ec1e,0xfcc101fa2e1efa2,0x5195102195dcc2c1,0x91b90b9051f1e519,0x259f991d59151517,0xe598959501d59359,0x576df9b9f9231d02,0x6d515d59b95259f9,0x2e535112e196d538,0xa353512e535d10f2,0xf1dd0c0d932e535e,0xed90c05ddf10fe10,0x20fd90852e020f42,0xd9420f320f0220f1,0x10101010e1d01010,0x590989520f190a90,0x1d89198919590f1d,0x209620fc9094b09d,0xc95924bc92c94b23,0x107901079101010,0x2e101204b1b4d012,0x1909190919101206,0x195972e222e35909,0xa6940d88a1959192,0xa7a697a1698a1697,0xa6986982e102d698,0x36d26d40dc3d92e8,0x6d6916946d06da2e,0x2e114dc6db6da6d8,0xd6d691d2ec2e69b,0xe030303030303019,0x3ae6d03ab93ae940,0x90b9e9b9e90303a2,0x63d016d9959e2e20,0x2cb5952ef2ef6d2,0x2025d2007d209b5d,0xd0500912d0c90890,0xfb054a950fb0fb22,0xa37d2b827dfb017d,0x3e32b13e992b03e3,0x3e2bd947d2bd92b2,0xb53e382b32b343e3,0x82bd92b82bd92b32,0x3e3973e63e2b02b1,53162680]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x2 : List (List Nat) := decS stop_W 32 [0x51d3d72fb4351d97,0x82430515b9982430,0x5179982430518999,0x182430518fa82430,0x430518b724ba6305,0x1d6d724305191d72,0x724305100d724305,0x305101d72430519c,0xa97243051491a824,0x24305162d7243051,0x51f3d724305111d7,0xd7243051bb72430,0x4e6d305172430514,0x185c82430518ac82,0x824630510a824305,0x5930517246302951,0x5172463051c9824,0x41930295182472d3,0x30517204d4305172,0x24d430518982414d,2]
set_option maxHeartbeats 0 in
theorem stop_I8x2 : LevelN true stop_T 8 stop_D8x2 := levelStep_fast (nl := 597) (nx := stop_X7) (decH stop_P8 954 [0xf72e012157d5050,0x208a067d093e5072,0x495d2b9828202021,0x51b92b92177d1241,0x7d2187d2820f2121,0x959f5d4959493497,0x95949fc491049fc4,0xe3b493b491549894,0x3b56d4997dfc49a3,0x64a74ab7d3b49a7d,0x4a07e0d14a74a64a,0xb94a8974a597141d,0x4a97d1cfd4a594a2,0xdd7dc7d4a66d76d7,0x42920f99484f4d83,0x32d84b3eb9994148,0x74c3e99499394994,0x3e779d3ea4d94d71,0x88fd7037370874be,0xa20f3737878f3e70,0x9b787877904e7797,0x7de91018c9b067d0,0xb20f29dae9da29e,0x67d024e14e9b8c9b,0xf7d8c054e44e34e,0x616101018c0e90e9,0xc9674e164e616161,0x212a2184e7901c96,0xb38a3121212121ba,0xf131939b3eb32ae,0xd8a3ebd20f3da3c2,0x1cc13a1d61deb3d0,0x42d32a42d35b34cc,0x3b3aa3193eae20f3,0x62d42d352d5b342d,0xa713bb9e9b9e933b,0xf1da17a131ba712,0x416902db1d81d7f2,0x4eb594e4108d4145,0x5141454545454095,0x56f3d454811da4e4,0xafa48a00d345d6d4,0xaa4194194aa4fa48,0x8a030f4da4da18d4,0xc4e00db4e8afa8a3,0x5ef4e34fae4ed4e,0x5d17b12a914fa434,0x12125e15ea912125,0x6367928d75d61606,0xd1031c96c945e35e,0x3255e7916303066d,0xb2aa219238d130f2,0x2230f21b38d1b3a1,0x1515121b38d65e1b,0x5e5a95a9575e1515,0x6196c961a5e495e8,0xeb5e65a08d656360,0x65c5e05a6c965a94,0x131bb1f9bb15a65a,0x3b993b99bb1bb17a,0x98d5e430f330f299,0xee5e99cdd2995b49,0x4f5e9942499499d5,0x30f4899940999479,0x106eddd994641425,0x26e994991b4116e4,0x50d46e36e08a104,0xb032013060d0b72d,0x50d048d13f4ea6d0,0x30303032050d350,0x69069258d03200b,0xd906968d9905e698,0x69078d69d9082d69,0x690869d969069d9,0x969069369d969069,0x17369d96956e069d,0xeab76e71972a66e7,0x58d737197ea73786,0xb630f78b738b088d,0xf730f08a1096e78,0x60d5050598d09c83,0xc2e5930fac01300b,0x9c3503a0b6e13a6e,0xb503050509cc6e0,0xc339392d03acd6e0,0xee6e7170ac004e3a,0x7ab7272727ab72f6,0x30f8698069065d72,0xe69d906907e9969a,0x869069069d969017,0x9069d969069d9690,0x969b30f01fd69d96,0x779f3e779717369d,0x6564605797879779,0xc95195195808d565,0x90298585053527e8,0x1293429429429192,0x94290970d37e4294,0x9404294294c29092,66]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x3 : List (List Nat) := decS stop_W 32 [0x5188243051890a8,0x24305180a8282d43,0x351e9724305186b8,0x517241930517246,0xfb430514982492d3,0x1f98240295121d72,0xba30515b82430295,0x18824ba305189824,0x72ca430162479305,0x59305172094ba301,0x5172fb4305199826,0x234d4305172cb430,0xb430172430291397,0x1aa6209301762097,0x2094301f6d720930,0x4631396243139d96,0x31d16243a2d0162,0xbc162430b2d16243,0x86962430cc162430,17153]
set_option maxHeartbeats 0 in
theorem stop_I8x3 : LevelN true stop_T 8 stop_D8x3 := levelStep_fast (nl := 597) (nx := stop_X7) (decH stop_P8 865 [0x294c70d290929129,0x298c12947eb92909,0x293029329362920,0x293029a8d0293293,0xa41a41a41a464e90,0xda57e64aa4616e41,0x64394640a79647b4,0xd392c30f39646464,0x9398967e639096b8,0x398a2d87e77e2390,0x9a2d97e392396396,0xd0a39239c8d6a2d3,0x4041439a2d2392d8,0x46489a9409a94041,0x414034a9eed48941,0xd936b4217d4e6da9,0xd314d8d935383a7e,0x309dd93d9f8d3ae8,0x80b90c0d9319d838,0xce30fd30fb7e80c,0xed90c04dd0c29db9,0xd98f2ed92af30fc7,0xfd7e80808d90808,0x40f0240faa140f04,0x440f282d9aab9193,0x2640f2f7ee7e540f,0x1491492192aa2828,0x9149149549175d49,0x9eb49149135e4914,0x49149186d6949094,0x2008e21282d92869,0x969202028e24b18e,0x90698906906995e9,0x9069069069aa6956,0x6950691906939d06,0x69049d6908d7e690,0xa404041404794104,0x4141c4791c414047,0x4d1c59d141479479,0x2d1a4140341c0947,0x2d81a81a691ae5eb,0x1a48e81a838e1a13,0x8e78e1a68e58eb2d,0x81a898e740f1a288,0x908ed1a391a11a1b,0x9b8e1991e095a8e0,0x5e8ed8ec8e009790,0x909e79019baf8e19,0x791840f1902e7951,0x3ab7989791797791,0x8b29e119e31b2e2c,0xe3940fab39e3ab31,0x9e69d32c359eab49,0xd32c8b2c3a40f2c6,0xb73e3b40f8b11992,0x496c496c496c4938,0x6c495496c85d496c,0x959498954914955e,0x9e6c56c4954956c4,0xd21999e89e679d27,0x2c92192c921926b8,0xd279d21979d19a9e,0x9a9b9a9e93791989,0x79ba79379a9c40f7,0x9ea7937962e3792a,0x90a5d890890d40f7,0x9d890596959b9e00,0x8906a5942ec7e09,0x2097215d8908978d,0xc9e0916161190927,0x9da3da9d09616109,0x63d80e09d9dc9d1b,0x966dd9e109e9dd9e,0xf9d009190919e9e0,0x91090ad79090e091,0x70e1d7009f9e45d7,0xaba06a070a907070,0x259080d6a0aef906,0x2dc2de8e06a1aef9,0xadf901ad6a30e59d,0x590590b4d6af9592,0xf2de2dd8e5594bf9,0x3f92ae36d6a20e59,0xaf9594adf953adf9,0x9e3ae6ad95ad80d6,0x9a4d35923e34ae53,0x7a5ae5909e1d0955,0x40fc9092597ac959,0x89c9098909c959e,0x9c989c93d0e0a7e3,0x9cb050fc9f40f098,0xd19090dc9cbc92c,0xa150f590192a0599,0x5950593590590302,0x350f0919250f0979,0x9010159212016ae0,0x7ae2edf5e8909890,0xc1dc3e9ae78e88ae,0x6ad09809aae0a26e,0x817d0a9ad8ad7ad8,699658]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x4 : List (List Nat) := decS stop_W 32 [0x301397207d430517,0x209430154d72444d,0x30517824630515b8,0x1882463051aa8246,0x2465930518246305,0x57897243055b897,0x3051724305877243,0x982fb43051882479,0x463510a72463051a,0xd305172463295172,0x972427d305172417,0xb2d1f97243031d1e,0x172464d305172430,0x474d30517247a305,0x7d0517242b305172,0x2d0d430518982433,0xa13972d0d4305188,0x624308a169724308,0x32951d9743016999,0x24305a139724]
set_option maxHeartbeats 0 in
theorem stop_I8x4 : LevelN true stop_T 8 stop_D8x4 := levelStep_fast (nl := 597) (nx := stop_X7) (decH stop_P8 981 [0x1791791791979179,0x59095955940d5979,0x5940d596a1ae597a,0x7597597595595595,0x59bae70959759759,0x8a20108a08a0597,0x20203207a3bad08a,0x3140d6ae712cae03,0xf1302d1ea1dae01,0xd110d1afdcad1645,0xead7dad1d0d10dc3,0xfadc9d709eae3ad,0xd10e8d73d0bd48d1,0x1dcadfae16b6e1ca,0x101eaf1e10e4d14,0xbef9d00be5010101,0x39011bef8d050100,0x88e8232d901391be,0xbc31a18d37dbc2be,0xa8101650f550f1a3,0xd98ad9dadb4e3be8,0xd92bd094be4ad1bd,0xd68dd8d96d8287ad,0xe65be129e4bd823b,0x5d7bed913e1ded6b,0x74b750f73ae37170,0x737abeab9be78be3,0x74b73bbe69d7375,0xf8b70378bcbe72c7,0x738b363e92d73850,0xbe030ebe030dbe8b,0xd40b9a50f950f0e,0x465bd6fbe0401967,0xe437e01d0df0e0ce,0x5bd63ce02ce52d1c,0xbd04096464060460,0xd08bda9d7bd6bd5,0x410d4a8d024d101,0xe65ac4d59d97d414,0x7b1818161619bd4c,0x2d5cefdd1b9bd65a,0xe61e0d7ce48e6ce5,0xdbbdabd9bd8ce157,0x4dcbddad16ad5ab9,0xa65a153d5a1c8d63,0xd803d803db2dd4d5,0xe8ace9ceb2d7ce03,0x7ab93b97ab92be9a,0x32dbce897eb913b9,0x81b9b50f19b91cce,0xeb93923390a399ed,0xec50f390a28d39dc,0xa390a0945e0a39dc,0x7d96d0a390939890,0x6fd39879391b3925,0xfa3a00d3a3989ece,0x37d3a03a13a0fa3a,0xe3a33a92efa3adbd,0xe3a00d2ae3a00d3b,0xafa3a1de00d0defc,0x4defa3afa3de2de3,0xdea6e3a19e13adbd,0x5eae2d53adbd03e5,0xbd1312deb6da9e51,0x550d550d512d8d50,0x53253e88d69d5252,0x3dec6d806913d0d9,0xd913d073d13d313d,0x807d7def2d6de3bd,0x9d8083d9050508d9,0x938de069ebbe8d94,0x972a07170707d93d,0x70707070707ea071,0x8923232070707071,0xab93ae9232323232,0xe923d50f23a09de3,0x95a954ba952b90b9,0xde5a95a95a95a95a,0xf51514145b90b90a,0xb52a5db5bdedbe50,0x2d95db5db57a535d,0xf997b18d99899399,0xbe993999fae7bf50,0xded92a060fcded97,0xaa998d93d932328d,0x93d9aa3919991939,0x9099ede7be7d282d,0x25202aa282160f29,0xeebd56fde5652b96,0xd519c95195196277,0x5250b525250b5260,0xa403089d525190ee,0x3019c90190403a43,0x90b94e9030303030,0x3984914904914964,0x490491497b64e149,0x3906939139491491,0x3910974e13979391,0x2391793913910a79,0xe2092f8ec92c92ba,0x1eee6e2c944dec15,0x91eec92c9fbd2c92,0x525e00920c90892c,0x5f6e9ad254d054a9,0x8898d5d20260f020,0xf987dd1d31d89c1d,0x7d5d5d8f95c7da7d,0xd2d0cd208282822,0x92c9592092820282,0x592592c95920]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x5 : List (List Nat) := decS stop_W 32 [0x15b697243015b397,0x6972430173972430,0x7243018397243017,0x4308a172094303b1,0x9c8243047d517209,0x30518a1d82430518,0x157d743029518724,0x624305184d724305,0x308a516b727b4301,0x9897243051e9f982,0x2430169897243013,0x30189720943015b7,0x1872094301772094,0xc2d4ba3017209430,0xcc1772430bc18972,0x972430139d972430,0x46301da72430169d,0x301d97246051d972,0x972430139e972094,0x2430139f]
set_option maxHeartbeats 0 in
theorem stop_I8x5 : LevelN true stop_T 8 stop_D8x5 := levelStep_fast (nl := 597) (nx := stop_X7) (decH stop_P8 879 [0x90d206ab1e090d20,0xe21cd202bad090d0,0x1cd21cd202360fd1,0xa609460f0a87d202,0xa50a30a00a00e090,0x3d6bd0a79f0d81d0,0xa51ad3adead0abd9,0xd7950a2cd79044d0,0xa9a090a9a0a84d76,0xa512d0a00a9a090,0xd9ab3d8bd0a9ab1d,0xa9a54d0a5fad06a,0x89b8e098909c7d9a,0xe597c237c30ed27c,0xd7c5991d7c9ce58,0xbd095909dfd7c0af,0x92ad4ad1bd20989a,0x7c598999de6d7c25,0x902700900a893cd,0x20560f010107070,0x41012107b1201201,0xf41a489994099942,0x2ee243994ca48660,0x994991b4994e9b94,0x2760f995a99147ae,0x1b9981960f860f99,0x9138e990edd99199,0x1b993ee1b99791b9,0xa991b991b991b99,0x3edca339ca897999,0x85ee6b3394ee34ed,0x8939821d39bce98e,0x7ee8953dca86eeca,0xe07e6bf6d99d8909,0x8d6b66b66b18e871,0x39d6b86b80cd3bd6,0x1010108ee02a010,0x22a21921962108ee,0x26262ea1b60fa60f,0x9eea92626dae2626,0x989f9ee9e51ea959,0xb5da919a9592aee5,0xa919a989a9c60f59,0x4920101910198959,0x5e3a495491495491,0x1b1498498949249a,0x4984915491949549,0x309849819d4984cd,0x911e309309d60f09,0x9309bee32fcd3035,0xcd36bd093efda8e0,0x2074db92e9b90e95,0x31ea0d84090091c0,0xdd4012d48a0da1d4,0x90091c091c091c0,0x41c0cee0cee08bd,0x1c1e06cd0a7d1c4,0x140920206cd06cd2,0x91404161d421ea0d,0x48962d4f60fe60f0,0xa9d7bd090dee489,0xb0d400960e010b0d,0x944c0956d4109404,0x676c9e7676769ee0,0x767bbd619677bd67,0x967676767cd7906,0x1262dbceee1ed289,0x916171dbcace68e,0xd10989b9dbbd0959,0xf6d89a0e0916122b,0x1791098909689091,0x9309798979179779,0x359fee3094c0930,0xe09309bdd3590fe3,0x43170f070f093fb,0x7676761964b94e94,0x609674ce673ce676,0xf906761fe7906767,0x5cd0f920206a34e0,0x209202080d6a206a,0xd20820d2d202854e,0x36a3f9282020288a,0x7d98d270f524b36a,0xfce3a2e6a3370f24,0xa3f924bef95eaef9,0x22fe6a36a7de3536,0x33e3c9549e8be36a,0x20ea3f7d052d3e32,0xe01030320380d203,0xcb2d9d0cb20cb44,0x3232328920202c2d,0xe9b9e909e2323232,0xb90b9e92323a02cd,0x50981d5c9470f52,0x50e5a955901d535,0xa959a93cd5a9b9a9,0x5b95905ad8cd5]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x6 : List (List Nat) := decS stop_W 32 [0x51f972430169f97,0x1e97246301397246,0x2094301f97209430,0x9463017246301697,0x898241b305189820,0x305182c82431c051,0x4d1624305183c824,0x74302951e9724309,0x51490a8267d43051,0xaa82305170a72430,0x630511a8243051e9,0x5177d7242b051624,0x72430516b9982430,0x97d51724305187d,0x5172c2d43016243,0x24305189d98243ab,0x517d98243a7d0517,0x17243b7d05172430,0x430518d982436a05,0x2430518bd982]
set_option maxHeartbeats 0 in
theorem stop_I8x6 : LevelN true stop_T 8 stop_D8x6 := levelStep_fast (nl := 597) (nx := stop_X7) (decH stop_P8 1000 [0xd50509b1d5c95db5,0xb50690db5db5db22,0xe02d15db9cd5aadd,0x1051501acdade585,0xacd585185c960d5,0xd184bd1b94de1b91,0xcdbcd2fe5ad8cdac,0x119db9849d015159,0xf95151cc1d6e5cbe,0xd72dc8e04b36a4b3,0xd6af9bad310e5982,0xbdf90eadf9c4e326,0xd380d6a36a3f9591,0xd6a36a35978d35fb,0x3c903fe66e36a28c,0x2d2059094d359cde,0x9202aa51d2592096,0x7cd04d9959570f20,0x5909d2990ad0e9d,0x54b5a95a958924cd,0x5a9bcd5a95a95a9,0x2d82dd95a954cd79,0x80690f1dd9c947df,0xd69f969e4e1de46d,0x87add9f90fadf9a1,0x8d99cd808d905080,0x5fe04fe86e59eabe,0xb2b0d12d922d69c9,0x1db0d1d4e0de06dc,0x122bd127f9dc9d16,0x72d5b0e2152cb2cb,0xebcdcb09d07d2e2d,0xc6e576e9be1cb2ba,0x98d2770f670f7119,0x51db0d2dde43e719,0xe29f1daee25214b5,0x9291293e92901efe,0xd0ce29e929e929e,0xe929e929e9a0d29a,0x29402970fe29e929,0x9029429342914294,0xc2909291ce429092,0x1a231a2141294294,0xda262162ccd870f2,0xeb3e1accd2ee21a2,0xf21a6ceccd1a6b06,0x47946b5ee8ae2970,0x4394893940939409,0x3940948939439439,0x48ce13ee4141a41a,0x9ba09aed4aae7c39,0x92c959232a70fc90,0x3a823289232c959c,0x9197917902303ab9,0xd161617917917917,0xe1616096eb6fe6eb,0x1613126189e696fd,0xd5656d3d121397fe,0x6aa60960961b6da6,0xc8dd3da8d656399e,0xdcd0bd48d5c0a60a,0x9139039d7d5c55c5,0x98b90395b3913903,0xe3903919390395b3,0x395b391390391f7,0x10390390f8d390ad,0xe80505f1d0d90c5e,0x6d8c70fb70f03027,0x950805d0e4d1414d,0xbe8d98080808080d,0x547e621980896e0d,0x19c9196287ed70f6,0x19219560d2c919c9,0xaa9119e70f25190b,0x13a91fb131baa912,0x14a04a04a131fba9,0xa89494a594914a49,0x4a49fed4a594a494,0x14a494a4927d4a49,0x190101010190c90,0xa01925f70f010101,0xe109505250195202,0x89c989080fc910e3,0xfbee20d2ceca20d,0x29ca3bdee20d2a18,0xea2933b429343293,0xaa4ea4f5d29280f4,0x439433baa4194194,0xe929e929129a3e3b,0x9029e929e929e929,0x9e929e929e9297a2,0x29e90295cd029e92,0xf98fe12a18fe31e9,0x1da480f380f1313,0xde4a01014e101061,0xfd812dd017a0101e,0x7d9d1ad0cbd101b,0xa0190101c5ddcd01,0xe3dc101019101902,0xeeedc2a3dc35ce9f,0xf3ea34eec0d3c0d,0xd39fec0d3193aa58,0x1a2c0db9e9b9e9c0,0x9b29b2e7dbc2680f,0xd816b1821628224e,0x2780f2ad29b29bcb,0x1296b0cd257d88ad,0x9e929f7de9029029,0x9e929e929e929e92,0xe929e929e929e92,0xe929e90290ae2]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x7 : List (List Nat) := decS stop_W 32 [0x515b8243051990a8,0x3029514982430d30,0x51aa72ba30517724,0xa62430150d62ba30,0x43029519b8243014,0x4d16b72dc4305172,0x824302914a724309,0x189f982430515bf9,0x243051891a824305,0x517e98243051fa7,0x5162430518f98243,0xd7263051c9725930,0xa2d08a17243051a4,0xe982430c7d517243,0x8a518982d0d43051,0x188240b305172430,0x724305ea624308a5,0x3051ac743051991a,0x9fa8243051b4d724,0x2430515c72430514]
set_option maxHeartbeats 0 in
theorem stop_I8x7 : LevelN true stop_T 8 stop_D8x7 := levelStep_fast (nl := 597) (nx := stop_X7) (decH stop_P8 835 [0x9fc189d393c39239,0x239593989bfeafe3,0x3c393c395390ee3c,0x3c393c393c393c39,0x392539239d7d3c39,0x8a08a20108a0393c,0x69bb69ca69202020,0xcfe069129d691690,0x43dca69cabb21d69,0xe69bb16d690969bb,0xa15a1c6d696691b7,0x5a10984d75a59d15,0x97917915a15a7fd1,0xe1d19791791c9791,0xe2d72d5909880f19,0x919591921959c2d2,0x82d7a0989c909890,0x89c989c959d2df2d,0x697b997a9909931d,0x990998993996999,0x969dfe9923d6ee99,0x699908e61e699909,0x7966956690796999,0x9197919ece79628d,0x7993e32e6979c97,0x9e85d79579379379,0xa9707070ba070707,0x90a5d8908907070,0xe89099699959dfe0,0x9028e5981e17e07e,0x4040fd890896de08,0xe10407a040404145,0x54145414040404e1,0x4944944c49409494,0x4494494494194945,0x4094340980f40449,0x4040409044c0b5e,0x40c4d404141e4604,0x3b97ab9ecd8b7d40,0x391b932d87ab93b9,0xdfc8fcecd119b919,0x1c1d871d91decde0,0x1b911d21d8b939b9,0x2d5b10d15c6b965c,0x1de7e19a099de9a5,0xa21fe9a015c605c4,0xd5b9a5b8b980b909,0xd2cd9a5b0e3d5b10,0x9a05cc5de8de9d7c,0x5e409454a9454a94,0x42bed489a9409a97,0xcce840b94a9bde48,0x4bdaad43cda94a94,0x93a9caeab48439d8,0xfeaba98b5bea92ca,0x88d58d2c4fea80f3,0xb80f8ba92c38b56e,0xce80fd80fc80f3a0,0x3090f0b30b3f80f9,0xb39c190fac0ab92d,0x3aac6be65de3d2e0,0xfe9cc939c4ae39c3,0xbac0b30b8de30b35,0xa912aa913ac83e30,0x9290f1da1ab131ab,0x2719213122da913a,0xf120ba02a0172727,0x965e1391020ea390,0x9039139b93963903,0x939b9393a84e3913,0x2922939b939b939b,0x429142942946297a,0x2924d42922924293,0x42941294294c2909,0xf9efe7efe72af971,0x4acfe7fe77a7382e,0xe590f490f7da78dd,0xd14255d690f424a4,0x9ad2424892092434,0x919142423fd48941,0xf790f6570d6219c,0x46e2c919c9196289,0x58519bfe25192195,0x77d58511d8e0ed1d,0xf2ca25895f4db7d1,0x2ca202eaa90f990,0xda131ba712a71202,0x841312d7137b90f1,0x94f944948403d494,0xa71449f94494494f,0xd715a17a131ba712,0x15a15af0]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x8 : List (List Nat) := decS stop_W 6 [0x1d90a7246308a518,0x7d7243051ea72435,0x2430519b7243051d,0x243051e7d7]
set_option maxHeartbeats 0 in
theorem stop_I8x8 : LevelN true stop_T 8 stop_D8x8 := levelStep_fast (nl := 597) (nx := stop_X7) (decH stop_P8 149 [0x2073fbd04b5ae010,0x2c1201205310105,0xd50525c2d0ea2012,0x626196c9650202dc,0xd6262b8debd6567b,0x96c96267e6fe6570,0x96afe25626536e2c,0xa90a90a90a90a90a,0x90f23d690ca10a90,0x69ea69ca023d02ac,0x290aa69ea29dd90f,0x3b3ddca0ca3b69aa,0x6903be2eb9e23d0,0x917917913b690469,0x79179a97917]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8 : List (List Nat) := (((stop_D8x0 ++ stop_D8x1) ++ (stop_D8x2 ++ stop_D8x3)) ++ ((stop_D8x4 ++ stop_D8x5) ++ (stop_D8x6 ++ (stop_D8x7 ++ stop_D8x8))))
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := (LevelN_append (LevelN_append (LevelN_append stop_I8x0 stop_I8x1) (LevelN_append stop_I8x2 stop_I8x3)) (LevelN_append (LevelN_append stop_I8x4 stop_I8x5) (LevelN_append stop_I8x6 (LevelN_append stop_I8x7 stop_I8x8))))
def stop_X8 := toC16 stop_D8
set_option maxHeartbeats 0 in
theorem stop_N8 : 262 = stop_D8.length := by decide +kernel
def stop_P9 : List (List Nat) := [[21,1,0,2,19,27,14,37,39,10,32,44,22,4,25,93],[16,89,75,59,69,56,43,87,68,440,456,81,426,388,92,66],[481,307,317,163,268,277,327,276,463,328,495,270,482,325,497,326],[504,55,505,67,507,64,490,97,94,198,430,431,296,432,369,370],[433,450,441,418,306,313,447,448,300,362,469,471,474,437,372,438],[316,509,410,289,309,72,259,491,460,442,352,498,427,179,487,488],[492,443,444,445,357,489,329,266,267,461,503,412,428,298,414,416],[446,373,407,312,367,303,265,413,429,299,415,379,449,408,314,409],[499,260,262,501,508,256,290,178,383,311,384,385,386,304,339,394],[340,395,322,201,318,358,389,348,253,405,319,359,209,258,390,459],[255,320,479,275,480,392,350,351,422,406,355,364,458,257,476,464],[478,274,417,288,371,382,368,425,475,323,396,402,333,398,375,354],[291,334,399,376,269,466,400,335,42,404,293,346,381,361,411,287],[331,496,374,343,278,393,330,439,308,387,363,341,493,342,494,272],[315,401,477,301,423,282,435,377,451,294,347,452,252,263,468,436],[378,254,424,295,284,472,261,302,380,337,264,473,420,453,285,360],[391,321,338,349,421,454,286,324,292,465,457,332,310,279,484,510],[502,403,462,365,511,485,455,397,273,483,512,486,344,297,353,305],[356,280,513,434,467,366,281,345,283,470,271,419,500,506,336]]
def stop_D9 : List (List Nat) := decS stop_W 22 [0x43051d9720943016,0x51f97243051e972,0x13962430511a7243,0xa517243016962430,0x5b72463051724308,0x7243051897243051,0x243051aa72430517,0xd43051724305187,0x510a72fb4305172d,0x5172430516b72430,0x7243051997243029,0x4305149724ba3051,2]
set_option maxHeartbeats 0 in
theorem stop_I9 : LevelN true stop_T 9 stop_D9 := levelStep_fast (nl := 262) (nx := stop_X8) (decH stop_P9 1028 [0x5c4c3c39892c391c,0x9c8c893957c396c0,0xb6d7aa6d96dbc0ac,0xc6d089ec089dc5cc,0x5e6dd6d000dfc589,0xa307df6d999a38a0,0x17d20302ba30a83a,0x93aa27d3293293ca,0x30d9929920d810d9,0xd9c50d40daa3993,0x90d80d70d230a836,0xd3da623b0d8a0d3,0xd34657d47d537d3c,0xd30603fa643ea667,0xdd0dc0d436351a77,0x11d63dc01d5f0de0,0x21d41a563636a0d3,0x7d4975970b59531d,0x49ba59a7d97d41d8,0x8490c7d491b59b7d,0x1d59d7d494492b59,0x9471d598594961d5,0xd84991dec81d41d5,0x931d4b1d594959a1,0x7d07049594959804,0x28d18d08d8a0f7de,0x1d094c1d09202904,0x290190f1d290e1dd,0x2d290402904202d4,0x39a938d395392901,0x68d58d53b7a48d19,0xd42d39a932d3922d,0x2da939562d391952,0xd1992d50d40d82d7,0x81d19a901d5b2da2,0x8a3b519d2dc2d5a9,0x3d03d394f2d39e2d,0x60d33d423d539191,0x591d194553d1943d,0x13778d174b1b963d,0xb913a3d93d83d73d,0x343dac92d98d88d,0x693a12abaa8d12a1,0xb3db8d32912935b1,0x12a12a133a1c3d01,0x6c9f3de3d031d3d3,0xb6c9d8dc8d04d8c9,0xc9d934d24d14dc96,0xcf8de8d82d72de3d,0x4d44d6b3d0a833d8,0x11d6d984d74d64d5,0xd19d09d8d9a1d0a8,0x69d59d49d0639d29,0x4dea6d989d79d1b6,0x272a4d24a702dd99,0x4b2e99a2a9d99de9,0x32922937bb9d2020,0xd1c22da4d24a7c9d,0x51d2e932e9f3d2e2,0xd8b4a72c4db4d3e9,0x60adf9d5a67e9dd9,0x2ad0601ad9b65a6b,0x8b5ad4adabda63ad,0xf2d2c32d8bd4d4a7,0xbf4de4d73d10d65a,0xd15dab61d05d5a6a,0x7ad6ad35d07c1d25,0x9ad099b18ad094b1,0xb09bb1780baad181,0xd7045dd4d7bad09c,0x113d5c4c52d35d55,0xd165d0983d20d14d,0x5d185dcb1e0dcb75,0xdcad070e1d091099,0x707fad02908eadda,0x93d124d21906c190,0x5da5d7910f0d7920,0xbd2bd1bd7b0bd50b,0x7bd6bd45bd4bdda3,0xbd0abdbb9bddb8bd,0x7555d7475dbdcbdb,0x30d34d423d7c62d5,0xf5d5e5dd5dc5da3d,0xd0920f1d571d06d4,0x9009406d7ebd0805,0x1d420cdfbd081901,0x96092041cd080802,0xc5d702cd16d09490,0x93cd069190097909,0x9c3d0670d244d621,0x79494cd080679206,0xd6cd070295cd026d,0x9cd8cd0b97a0b97c,0xe4d093acd02908f9,0x93d5d065d36d09f9,0xd64d54d31901900,0xd3f90f90346d0f98,0xd69bcd27179b1056,0x1b1ecd28102dcdcc,0xfcd2eb2fa1b93a28,0x6921ebe5d1261269,0x23a126253dbca2d,0x12166deb1626246d,0x6a21dd0dd6a7b252,0x56a275d76d6a4f4d,0xd42ccb2d3b2ddf5d,0xd4ca26dd5dd4dd3d,0x1a58dd20205b287d,0x41a52490d84d74d2,0x454fbdb486d5b1d2,0x5dfbb4d5402beaca,0xcc2d54a5dfb85d41,0x6d56d26dd3d463df,0xb25d1c4d512d86d6,0xd5b5d95d179dd17b,0xd94d100dbddaddd2,0xfa1dddcdd795bb0,0x14142b14edd14151,0xed19afdd0c810505,0x100b172ed6b1ed0,0xc5ed14db4ed3ed1,0x3d3c42d0c45d787,0x476d36d16d104d81,0xd1d4181d0d]) stop_cfg stop_I8 stop_N8 rfl (by decide +kernel)
def stop_X9 := toC16 stop_D9
set_option maxHeartbeats 0 in
theorem stop_N9 : 22 = stop_D9.length := by decide +kernel
def stop_P10 : List (List Nat) := [[37,39,44,42,261,262,273,263,264,265,257,252,258,260,253,259],[267,268,269,270,254,266,255,271,272,256]]
def stop_D10 : List (List Nat) := decS stop_W 1 [37946646]
set_option maxHeartbeats 0 in
theorem stop_I10 : LevelN true stop_T 10 stop_D10 := levelStep_fast (nl := 22) (nx := stop_X9) (decH stop_P10 33 [0x1930209876015043,0x9897969594913929,0xf9e92d9c91b92a99,10]) stop_cfg stop_I9 stop_N9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_I10 (by decide +kernel)

def T_raw : Nat := 6150456709060034544
def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [10, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 36) (p2 := 52) (p3 := 53) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_129881__k13
theorem PEqualNP.Outside.V_meta_129881__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6150456709060034544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6150456709060034544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := ⟨PEqualNP.Outside.V_meta_129881__k13.upper, PEqualNP.Outside.V_meta_129881__k13.lower⟩
