import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130520__k13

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

def s1_T : Nat := 0x606060606060606
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Y (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8,16,32,64,128]
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM (toC16 s1_t.cuts) (toC16 (s1_t.kws.map mkKwM)) := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c]]
def s1_P1 : List (List Nat) := []
def s1_D1 : List (List Nat) := decS s1_W 2 [5514802]
set_option maxHeartbeats 0 in
theorem s1_I1 : LevelN true s1_T 1 s1_D1 := levelStep_fast (nl := 0) (nx := []) (decH s1_P1 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_X1 := toC16 s1_D1
set_option maxHeartbeats 0 in
theorem s1_N1 : 2 = s1_D1.length := by decide +kernel
def s1_P2 : List (List Nat) := [[1,0]]
def s1_D2 : List (List Nat) := decS s1_W 4 [0x163501340230233]
set_option maxHeartbeats 0 in
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := levelStep_fast (nl := 2) (nx := s1_X1) (decH s1_P2 3 [1]) s1_cfg s1_I1 s1_N1 rfl (by decide +kernel)
def s1_X2 := toC16 s1_D2
set_option maxHeartbeats 0 in
theorem s1_N2 : 4 = s1_D2.length := by decide +kernel
def s1_P3 : List (List Nat) := [[1,0,2,3]]
def s1_D3 : List (List Nat) := decS s1_W 1 [531]
set_option maxHeartbeats 0 in
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep_fast (nl := 4) (nx := s1_X2) (decH s1_P3 4 [12816]) s1_cfg s1_I2 s1_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_I3 (by decide +kernel)
def s2_T : Nat := 0x3e3e3e3e3e3e3e3e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Y (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32]
def s2_QM : List Nat := [1,64,128]
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM (toC16 s2_t.cuts) (toC16 (s2_t.kws.map mkKwM)) := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xeeeeeeeeeeeeeeee,0x2222222222222222,0xcececececececece,0xf2f2f2f2f2f2f2f2]]
def s2_P1 : List (List Nat) := []
def s2_D1 : List (List Nat) := decS s2_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s2_I1 : LevelN true s2_T 1 s2_D1 := levelStep_fast (nl := 0) (nx := []) (decH s2_P1 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_X1 := toC16 s2_D1
set_option maxHeartbeats 0 in
theorem s2_N1 : 2 = s2_D1.length := by decide +kernel
def s2_P2 : List (List Nat) := [[0,1]]
def s2_D2 : List (List Nat) := decS s2_W 4 [0x1063150341031033]
set_option maxHeartbeats 0 in
theorem s2_I2 : LevelN true s2_T 2 s2_D2 := levelStep_fast (nl := 2) (nx := s2_X1) (decH s2_P2 2 [16]) s2_cfg s2_I1 s2_N1 rfl (by decide +kernel)
def s2_X2 := toC16 s2_D2
set_option maxHeartbeats 0 in
theorem s2_N2 : 4 = s2_D2.length := by decide +kernel
def s2_P3 : List (List Nat) := [[2,3,1,0]]
def s2_D3 : List (List Nat) := decS s2_W 1 [4131]
set_option maxHeartbeats 0 in
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := levelStep_fast (nl := 4) (nx := s2_X2) (decH s2_P3 4 [12816]) s2_cfg s2_I2 s2_N2 rfl (by decide +kernel)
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
def s4_T : Nat := 0x1a1a1a1a1a1a1a1a
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Y (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16]
def s4_QM : List Nat := [1,4,32,64,128]
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM (toC16 s4_t.cuts) (toC16 (s4_t.kws.map mkKwM)) := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xeeeeeeeeeeeeeeee,0x4444444444444444,0xeaeaeaeaeaeaeaea,0xb0b0b0b0b0b0b0b0]]
def s4_P1 : List (List Nat) := []
def s4_D1 : List (List Nat) := decS s4_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s4_I1 : LevelN true s4_T 1 s4_D1 := levelStep_fast (nl := 0) (nx := []) (decH s4_P1 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_X1 := toC16 s4_D1
set_option maxHeartbeats 0 in
theorem s4_N1 : 2 = s4_D1.length := by decide +kernel
def s4_P2 : List (List Nat) := [[0,1]]
def s4_D2 : List (List Nat) := decS s4_W 4 [0x1063150310431303]
set_option maxHeartbeats 0 in
theorem s4_I2 : LevelN true s4_T 2 s4_D2 := levelStep_fast (nl := 2) (nx := s4_X1) (decH s4_P2 2 [16]) s4_cfg s4_I1 s4_N1 rfl (by decide +kernel)
def s4_X2 := toC16 s4_D2
set_option maxHeartbeats 0 in
theorem s4_N2 : 4 = s4_D2.length := by decide +kernel
def s4_P3 : List (List Nat) := [[2,3,0,1]]
def s4_D3 : List (List Nat) := decS s4_W 1 [4611]
set_option maxHeartbeats 0 in
theorem s4_I3 : LevelN true s4_T 3 s4_D3 := levelStep_fast (nl := 4) (nx := s4_X2) (decH s4_P3 4 [12816]) s4_cfg s4_I2 s4_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_I3 (by decide +kernel)
def s5_T : Nat := 0xe8e8e8e8e8e8e8e8
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Y (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32,64,128]
def s5_QM : List Nat := [1,2,4,16]
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM (toC16 s5_t.cuts) (toC16 (s5_t.kws.map mkKwM)) := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P3 : List (List Nat) := []
def s5_D3 : List (List Nat) := decS s5_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s5_I3 : LevelN true s5_T 3 s5_D3 := levelStep_fast (nl := 0) (nx := []) (decH s5_P3 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_I3 (by decide +kernel)
def s6_T : Nat := 0x2e2e2e2e2e2e2e2e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Y (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128]
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM (toC16 s6_t.cuts) (toC16 (s6_t.kws.map mkKwM)) := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P2 : List (List Nat) := []
def s6_D2 : List (List Nat) := decS s6_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s6_I2 : LevelN true s6_T 2 s6_D2 := levelStep_fast (nl := 0) (nx := []) (decH s6_P2 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_I2 (by decide +kernel)
def s7_T : Nat := 0x36e036e036e036e
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],true),(0x3333333333333333,3,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s7_y0 : SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_y1 : SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_y2 : SliceProp true s7_R s7_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_y3 : SliceProp true s7_R s7_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_y4 : SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],true) := mkSlice (w := 1) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_y5 : SliceProp true s7_R s7_T (0x3333333333333333,3,[0,3,2],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
theorem s7_Y : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_y0,s7_y1,s7_y2,s7_y3,s7_y4,s7_y5,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(3,[]),(2,[]),(1,[]),(0,[]),(5,[]),(0,[(1,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(2,[(2,1,2)]),(2,[(0,1,2)]),(3,[(3,0,1)]),(3,[(0,1,2),(1,3,0)]),(3,[(0,1,2)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(1,[(1,0,1)]),(0,[(2,1,2)]),(3,[(3,1,2)]),(2,[(2,1,2),(3,3,0)]),(3,[(1,0,1)]),(0,[(1,0,2),(1,1,2)]),(1,[(2,0,1)]),(1,[(2,0,2),(1,3,1)]),(0,[(2,0,2),(2,1,2)]),(1,[(2,0,1),(1,3,2)]),(2,[(2,0,2),(3,3,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Y (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64,256,512]
def s7_QM : List Nat := [1,16,128,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 29 29 511 7 9 512 0x40201008040201 0x7fffffffffffffff s7_PM s7_QM (toC16 s7_t.cuts) (toC16 (s7_t.kws.map mkKwM)) := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xffaaffaaffaaffaa,0xaa00aa00aa00aa,0xffccffccffccffcc,0xcc00cc00cc00cc,0xfcfcfcfcfcfcfcfc,0x3030303030303030,0xf0c0f0c0f0c0f0c0,0xeeeeeeeeeeeeeeee,0xc0c0c0c0c0c0c0c,0xf0a0f0a0f0a0f0a0,0xf0c0f0c0f0c0f0c,0x3300330033003300],[0x2222222222222222,0xc0c0c0c0c0c0c0c0,0xcceecceecceeccee,0xf000f000f000f0,0xfcccfcccfcccfccc,0xfff0fff0fff0fff0,0x3322332233223322,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0x4444444444444444,0xf0a0f0a0f0a0f0a,0xcc00cc00cc00cc00,0xcc44cc44cc44cc44,0xee00ee00ee00ee,0xff22ff22ff22ff22,0xf000f000f000f00],[0xa0a0a0a0a0a0a0a,0xf000f000f000f000,0xff30ff30ff30ff30,0xfc00fc00fc00fc,0x5050505050505050,0x3330333033303330,0xffa0ffa0ffa0ffa0,0xffc0ffc0ffc0ffc0,0xffa2ffa2ffa2ffa2,0xcc88cc88cc88cc88,0xff88ff88ff88ff88,0x5500550055005500,0xa2a2a2a2a2a2a2a2,0xb0b0b0b0b0b0b0b0,0xf3a2f3a2f3a2f3a2,0xaa00aa00aa00aa00],[0xfafafafafafafafa,0xff0aff0aff0aff0a,0xff0cff0cff0cff0c,0xccc0ccc0ccc0ccc,0x88aa88aa88aa88aa,0xff50ff50ff50ff50,0xbbaabbaabbaabbaa,0xccc0ccc0ccc0ccc0,0x33cc33cc33cc33cc,0xccfcccfcccfcccfc,0x4c4c4c4c4c4c4c4c,0xc4c4c4c4c4c4c4c4,0xcae0cae0cae0cae,0xecececececececec,0xcececececececece,0xdcdcdcdcdcdcdcdc],[0xffeeffeeffeeffee,0x8c8c8c8c8c8c8c8c,0xcc0ccc0ccc0ccc0c,0xf050f050f050f050,0xaa88aa88aa88aa88,0x22002200220022,0xff44ff44ff44ff44,0xf4f4f4f4f4f4f4f4,0x5544554455445544,0xec00ec00ec00ec,0xc4c0c4c0c4c0c4c,0xfcf4fcf4fcf4fcf4,0x22aa22aa22aa22aa,0xeeaaeeaaeeaaeeaa,0xfcf0fcf0fcf0fcf0,0xeecceecceecceecc],[0xddccddccddccddcc,0xf0faf0faf0faf0fa,0x30f030f030f030f0,0xcfcccfcccfcccfcc,0xaeaeaeaeaeaeaeae,0xafaeafaeafaeafae,0xcfcecfcecfcecfce,0xcf8acf8acf8acf8a,0xfc30fc30fc30fc30,0xfcecfcecfcecfcec,0xfc0cfc0cfc0cfc0c,0xa0a2a0a2a0a2a0a2,0x30b030b030b030b0,0x3c3c3c3c3c3c3c3c,0xffc4ffc4ffc4ffc4,0xfc54fc54fc54fc54],[0xc0eac0eac0eac0ea,0xf0a2f0a2f0a2f0a2,0xf4c0f4c0f4c0f4c,0xfffcfffcfffcfffc,0x30003000300030,0x44cc44cc44cc44cc,0x88cc88cc88cc88cc,0x3232323232323232,0xfa00fa00fa00fa,0xc8c8c8c8c8c8c8c8,0xfca8fca8fca8fca8,0xc0c4c0c4c0c4c0c4,0xf3c0f3c0f3c0f3c0,0x3f2a3f2a3f2a3f2a,0x6666666666666666,0x30ba30ba30ba30ba],[0xff32ff32ff32ff32,0xc8c0c8c0c8c0c8c,0xf0c4f0c4f0c4f0c4,0xf4c4f4c4f4c4f4c4,0xf030f030f030f030,0xf0fcf0fcf0fcf0fc,0xaaeeaaeeaaeeaaee,0xaaa0aaa0aaa0aaa,0xaa22aa22aa22aa22,0xc0ccc0ccc0ccc0cc,0xa0aaa0aaa0aaa0aa,0xafaaafaaafaaafaa,0xfaaafaaafaaafaaa,0xeca0eca0eca0eca0,0xce0ace0ace0ace0a,0x44f444f444f444f4],[0x3b0a3b0a3b0a3b0a,0xa0eca0eca0eca0ec,0xace0ace0ace0ace,0x7530753075307530,0xf080f080f080f080,0xce00ce00ce00ce,0xa8fca8fca8fca8fc,0x30fc30fc30fc30fc,0x7474747474747474,0x3302330233023302,0x54fc54fc54fc54fc,0x3320332033203320,0xf080f080f080f08,0xb8b8b8b8b8b8b8b8,0xcfc0cfc0cfc0cfc0,0x7770777077707770],[0xba30ba30ba30ba30,0x88f888f888f888f8,0xeee0eee0eee0eee0,0xffecffecffecffec,0xb3a0b3a0b3a0b3a0,0xffceffceffceffce,0xee0eee0eee0eee0e,0xbbb0bbb0bbb0bbb0,0xf0d0f0d0f0d0f0d0,0xf0f2f0f2f0f2f0f2,0x5f4c5f4c5f4c5f4c,0xffaeffaeffaeffae,0xeee0eee0eee0eee,0xaeeeaeeeaeeeaeee,0xa222a222a222a222,0x22ee22ee22ee22ee],[0xee22ee22ee22ee22,0xffc8ffc8ffc8ffc8,0xfac8fac8fac8fac8,0x3310331033103310,0xe0eee0eee0eee0ee,0xff8cff8cff8cff8c,0xa200a200a200a2,0xbb88bb88bb88bb88,0x2f222f222f222f22,0xdc00dc00dc00dc,0x50dc50dc50dc50dc,0x7744774477447744,0x4f444f444f444f44,0x32003200320032,0xccfeccfeccfeccfe,0xfeeefeeefeeefeee],[0x8f888f888f888f88,0x3032303230323032,0xff4cff4cff4cff4c,0x7350735073507350,0xae0cae0cae0cae0c,0x32fa32fa32fa32fa,0xf5c4f5c4f5c4f5c4,0xdc50dc50dc50dc50,0xd5c0d5c0d5c0d5c0,0xfa32fa32fa32fa32,0xc8fac8fac8fac8fa,0xaf8caf8caf8caf8c,0x3f0c3f0c3f0c3f0c,0x22f222f222f222f2,0x5d0c5d0c5d0c5d0c,0xfcdcfcdcfcdcfcdc],[0xf888f888f888f888,0x2e2e2e2e2e2e2e2e,0xf222f222f222f222,0xf444f444f444f444,0xf0e0f0e0f0e0f0e0,0xf0e0f0e0f0e0f0e,0xa888a888a888a888,0x222022202220222,0x5444544454445444,0xeac0eac0eac0eac0,0xc0c8c0c8c0c8c0c8,0xae00ae00ae00ae,0xe2e2e2e2e2e2e2e2,0xffdcffdcffdcffdc,0xddd0ddd0ddd0ddd0,0xfeaefeaefeaefeae],[0xf2a0f2a0f2a0f2a,0x4f4c4f4c4f4c4f4c,0xf2e0f2e0f2e0f2e,0x30c030c030c030c,0x30c030c030c030c0,0xf0e2f0e2f0e2f0e2,0x2a202a202a202a2,0xb3a2b3a2b3a2b3a2,0x33a233a233a233a2,0x5566556655665566,0x66006600660066,0xf3c0f3c0f3c0f3c,0xff66ff66ff66ff66,0x8cae8cae8cae8cae,0xccaeccaeccaeccae]]
def s7_P2 : List (List Nat) := [[14]]
def s7_D2 : List (List Nat) := decS s7_W 5 [0xd34193a349d900d3,0xfab913fab920d991]
set_option maxHeartbeats 0 in
theorem s7_I2 : LevelN true s7_T 2 s7_D2 := levelStep_fast (nl := 0) (nx := []) (decH s7_P2 1 [0]) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_X2 := toC16 s7_D2
set_option maxHeartbeats 0 in
theorem s7_N2 : 5 = s7_D2.length := by decide +kernel
def s7_P3 : List (List Nat) := [[14,21,23,6,30,27,31,33,32,29,11,28,26,20,16,25],[2,12]]
def s7_D3x0 : List (List Nat) := decS s7_W 32 [0x68d11d14da214a4,0xaa4081d132e0d154,0x191d448a97421db,0x408252d44081d144,0xd144092d144491aa,0xd234092d1346081,0xa2d1340b913b46f,0xd401388d440178d4,0x2d340b92c3401391,0x9100d40b93b30b9a,0x32ca7549a23a5444,0xc0d49a21bb4fa8a1,0xfb5949a299540191,0x1398d4049d0d1413,0]
set_option maxHeartbeats 0 in
theorem s7_I3x0 : LevelN true s7_T 3 s7_D3x0 := levelStep_fast (nl := 5) (nx := s7_X2) (decH s7_P3 16 [0x3909381071296319,301079]) s7_cfg s7_I2 s7_N2 rfl (by decide +kernel)
def s7_D3x1 : List (List Nat) := decS s7_W 32 [0x3441915413fba8d4,0x999546da8340193a,0x45a1913415975401,0x40193a54001d49d9,0xd40c8d13413fbb8d,0x9993441917442100,0x19121d41913fb401,0x9413594a44159540,0xd8d423ca4a46fa15,0xf8d4021e8d4011d1,0x4605b246023c4021,0xd405b4914fa2169,0x11a4021cd9402d91,0x141d4fa04914ea4,4]
set_option maxHeartbeats 0 in
theorem s7_I3x1 : LevelN true s7_T 3 s7_D3x1 := levelStep_fast (nl := 5) (nx := s7_X2) (decH s7_P3 15 [0x6903520504095904,18]) s7_cfg s7_I2 s7_N2 rfl (by decide +kernel)
def s7_D3x2 : List (List Nat) := decS s7_W 32 [0xa402109d46049d94,0x2eb402119d41b214,0x1329d46020d5464,0xb472d2154cb5a214,0xb2745a0491402990,0x4023c7451d421405,0xa4049d910d46fa21,0x4a439d021451d411,0x31d409914b41f96a,0x423a4dc5a2140991,0x54fa0109411a7546,0x694a404999142d97,0x461d214ea48142e9,0x2159d402149d4]
set_option maxHeartbeats 0 in
theorem s7_I3x2 : LevelN true s7_T 3 s7_D3x2 := levelStep_fast (nl := 5) (nx := s7_X2) (decH s7_P3 11 [0x8914252102796]) s7_cfg s7_I2 s7_N2 rfl (by decide +kernel)
def s7_D3x3 : List (List Nat) := decS s7_W 9 [0xd45ab92345a014b4,0x82d402998c442171,0x9d97405b10940299,0x141d54020d75404]
set_option maxHeartbeats 0 in
theorem s7_I3x3 : LevelN true s7_T 3 s7_D3x3 := levelStep_fast (nl := 5) (nx := s7_X2) (decH s7_P3 1 [0]) s7_cfg s7_I2 s7_N2 rfl (by decide +kernel)
def s7_D3 : List (List Nat) := ((s7_D3x0 ++ s7_D3x1) ++ (s7_D3x2 ++ s7_D3x3))
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := (LevelN_append (LevelN_append s7_I3x0 s7_I3x1) (LevelN_append s7_I3x2 s7_I3x3))
def s7_X3 := toC16 s7_D3
set_option maxHeartbeats 0 in
theorem s7_N3 : 105 = s7_D3.length := by decide +kernel
def s7_P4 : List (List Nat) := [[0,1,3,6,7,4,2,15,10,5,8,12,11,9,13,16],[18,14,24,17,20,21,22,77,62,87,34,44,42,46,66,73],[82,118,116,103,123,115,56,64,59,72,31,37,122,76,97,67],[53,74,78,111,121,92,110,96,133,126,113,120,93,101,131,127],[107,105,88,55,23,26,80,48,54,43,50,33,57,52,60,29],[38,75,65,69,63,71,89,58,68,86,90,130,108,112,104,95],[102,132,84,100,94,125,25,117,85,129,128,98,114,119,106,99],[19,30,81,36,32,79,40,45,51,109,83,39,47,41,91,124],[70,61,49,35]]
def s7_D4x0 : List (List Nat) := decS s7_W 32 [0x4011aa9502491d95,0x54da04915421a955,0x758b212a35421a97,0x595601933958b213,0x35c9404915601c0d,0x35da213695c91b21,0xd50253d1350243d1,0x3d56da2135021363,0x11a4c94215502137,0x383d5021300d5049,0x20c15021393d5021,0xe0d135402d0d1540,0x821bb50213a3d502,0x20c3759a2136950,0x6083f951b0b3d135,0x8260d35]
set_option maxHeartbeats 0 in
theorem s7_I4x0 : LevelN true s7_T 4 s7_D4x0 := levelStep_fast (nl := 105) (nx := s7_X3) (decH s7_P4 45 [0x2d511a37341049c3,0x2ea109502123da7,0x1b4fa30b4343fa14,0x69ea5747ac0]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_D4x1 : List (List Nat) := decS s7_W 32 [0x55402e0d15640825,0x3ca508229e950827,0xaca50820a7950229,0xc36954081f950230,0x3c1d508a12c35025,0x20c155482155082,0x75682375082130d5,0x9508a13b40f0d23,0xf975da08135021db,0x82750213c3d5083,0x50823d1d56082554,0x50f0d213508240d1,0x6b56024c356020c3,0x5540d0d11a59a213,0x9a21355080d189]
set_option maxHeartbeats 0 in
theorem s7_I4x1 : LevelN true s7_T 4 s7_D4x1 := levelStep_fast (nl := 105) (nx := s7_X3) (decH s7_P4 40 [0xdc1092bcc1b406bc,0xa3b1ec2a5695992b,0xd00dfcc97c9093a3,0x923a61a169ead910,368545]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_D4x2 : List (List Nat) := decS s7_W 32 [0x213e3d50213d3d5,0x9569a21350821db5,0x50213f3d50240d10,0x5021304d58b01309,0x959a2154021314d,0x30956213aa5023a3,0x24d50131c6a5622a,0x3aa54001d2150213,0x10955012d2135421,0x334d5021bb095c90,0x4c3754024c151b01,0x25c2a354025c1502,0xac139554012d2150,0x8270d35029930950,0x4210955019135950,43583829]
set_option maxHeartbeats 0 in
theorem s7_I4x2 : LevelN true s7_T 4 s7_D4x2 := levelStep_fast (nl := 105) (nx := s7_X3) (decH s7_P4 48 [0xd1659a90920d609,0x40b94a3a519040d3,0xb3b92ac2903510b6,0xda6259d913051790,0x30d591b03924b]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_D4x3 : List (List Nat) := decS s7_W 32 [0x501359cc50135955,0x502144d3501913fc,0x5401097a5da02291,0x134081a95549a021,0xaa40210930d5054d,0x18935023a0955421,0x35975083a9750a0d,0x1364d560b9193501,0x174d3508291f9502,0x21aa55c96421502,0x501913e956135975,0x5c92134a50192913,0x5019130a50191379,0x134c921755601595,0x137561912a35011d,1561]
set_option maxHeartbeats 0 in
theorem s7_I4x3 : LevelN true s7_T 4 s7_D4x3 := levelStep_fast (nl := 105) (nx := s7_X3) (decH s7_P4 39 [0x39197960d0950de9,0x1a394940d370d129,0xbdc0345bbc09295a,0x2d7bcc5a1922a296,0x280d3923992d8]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_D4x4 : List (List Nat) := decS s7_W 32 [0x55401594021384d5,0xd5950191375021ca,0x154401091a560121,0x1913556401915019,0x1913bc50b933940,0x5023ca7501913cc5,0x4a4d021350294d13,0x9595601913501595,0x3a9502913595013e,0xa595013795955a21,0x4d35021f9d950130,0x21ca56401595021b,0xd02135612a359540,0x1915548b011a5c4,0xc019135013bc5956,7]
set_option maxHeartbeats 0 in
theorem s7_I4x4 : LevelN true s7_T 4 s7_D4x4 := levelStep_fast (nl := 105) (nx := s7_X3) (decH s7_P4 55 [0xa7b19e949b2da2d3,0x4f9a0d90dc2d4b86,0x98f9b0d8b6a32919,0xb6bc0d8b392810d8,0x4a19b5a39e949507,0xe0d394d2d0d0d7a5,0x50d49b9402]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_D4x5 : List (List Nat) := decS s7_W 32 [0x502d4d1356023ca5,0x9135401914408491,0xe4d35021f94a5401,0x83a954da0215021,0x601359560f4d1356,0x5c94010954021aa5,0x521369aa52132baa,0x56005d1357c01359,0x9154081a9548b021,0x15540135954001d4,0xc5950b9133959a02,0x21554021eb5013f,0x22d1a50213b695ea,0x40219c5ea4214401,0x9b02155ea42135]
set_option maxHeartbeats 0 in
theorem s7_I4x5 : LevelN true s7_T 4 s7_D4x5 := levelStep_fast (nl := 105) (nx := s7_X3) (decH s7_P4 73 [0x2d46a294370d6906,0xab60db92f9f929e,0xd20d32925239134,0xf0d41a39140529bc,0x29200de9730f2d69,0x1d59917a194295b4,0x42911d4bba903d30,0x490113d061]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_D4x6 : List (List Nat) := decS s7_W 32 [0x21315d5032d2135,0x5405b21540109395,0x21342d54049110d,0x5d9b0215022c3695,0x50214a5502152d42,0x502293ab562292a3,0x502379ab5021335d,0xd5c90ac15560238c,0xab56029c356021b0,0x502355dab50245d3,0x50d29135021365d,0x50d137950275d135,0x5542175564011a50,0xeb35081895502997,0x134a508298935602,0x5a28a13562]
set_option maxHeartbeats 0 in
theorem s7_I4x6 : LevelN true s7_T 4 s7_D4x6 := levelStep_fast (nl := 105) (nx := s7_X3) (decH s7_P4 44 [0x1d0a030a021dcb52,0x10092bebdb493513,0x23d3092579b94202,0x955bfb69a8a10a9,51099]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_D4x7 : List (List Nat) := decS s7_W 32 [0x5014b369560ec135,0x585d02135029910a,0x50213a5d5095d213,0x55029913a5402397,0xd135021e94a56217,0x1350a0d13f9502b5,0xb556402d95c5d02,0x23955023a755021,0xb021d5d502993756,0x21e9d9541b02159,0x5a021ba5021e5d35,0x5cb021555a213695,0x9135011a5464020b,0x14b540213f5d5604,0x26c375021e1d550]
set_option maxHeartbeats 0 in
theorem s7_I4x7 : LevelN true s7_T 4 s7_D4x7 := levelStep_fast (nl := 105) (nx := s7_X3) (decH s7_P4 64 [0x390625241d59052a,0xc61d1eb5a61c151d,0x81d171d3c65204a2,0x20134497311991d6,0xaa9490490601a1d5,0x941db9033d769709,4987141]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_D4x8 : List (List Nat) := decS s7_W 32 [0x21316d5021306d5,0x4021d9550210bd95,0x95021fccc50131d5,0x5021326d50229e96,0x95cb02179545a021,0x5021336d501390d7,0x50256d135021346d,0x75026c1550b9137a,0x62d560131a540491,0x13fb501341d40213,0x136a5066db923562,0x4b794021376d51b2,0x2186d55023d97501,0x21c0d502162d550,0x5421395542189556,2268851]
set_option maxHeartbeats 0 in
theorem s7_I4x8 : LevelN true s7_T 4 s7_D4x8 := levelStep_fast (nl := 105) (nx := s7_X3) (decH s7_P4 52 [0x1b1d194591c8a160,0xaec891210a1daa2c,0xfbcb2143d55caa02,0xd059521879e0d80d,0x901964c18a9959c1,23879073]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_D4x9 : List (List Nat) := decS s7_W 32 [0x40299895560231c5,0x213560213b5fa021,0x212c540211c596d0,0x13a6d551d0213540,0x3a8955402110d502,0x2133c50219c5502,0x602121d502189bb5,0x402122d5021b6d35,0x502998935021eb55,0x6d56081935608893,0x1a5402142d50213c,0x2b50109395540189,0x23502189db5ea213,0x2150d6d21356032d,0x5b213505b214ea40,0]
set_option maxHeartbeats 0 in
theorem s7_I4x9 : LevelN true s7_T 4 s7_D4x9 := levelStep_fast (nl := 105) (nx := s7_X3) (decH s7_P4 68 [0xc901d7ce1d3d1d21,0x5189987c153d3fc,0xc306288c38cd0d7a,0x8c314b87c0663d19,0x9a911d4140291636,0xd21d329428439fb5,0x13c90a51df1]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_D4x10 : List (List Nat) := decS s7_W 32 [0x2e6d13502ac9915,0x549b021502991ba5,0x42136a4a54049139,0x9523697975049179,0x395dc021550ec136,0xa31d556421756402,0xf6d1356023a55013,0x13694a5ea0813502,0x65a21355a0210a52,0x2117d35007d2135,0x54020b7502127d35,0x935049137540213a,0x37d5061d21356029,0x96a5021db3950213,0x950291390d50291f,14418455]
set_option maxHeartbeats 0 in
theorem s7_I4x10 : LevelN true s7_T 4 s7_D4x10 := levelStep_fast (nl := 105) (nx := s7_X3) (decH s7_P4 60 [0x3ba12d0949d1d02d,0xd90997aa99ab0a01,0xca491c6a64f1d390,0xd2c02909bba0d22d,0x43065016bdb32dc1,0xa051053b8b70ca60,0xdb32dab7]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_D4x11 : List (List Nat) := decS s7_W 32 [0x21f1d55021347d5,0x3540299154081895,0xd50270d33956023a,0x1bc5213fb4021357,0x21551b0229157c02,0x56020b3504915464,0x15560299550131a7,0x695061d2155067d2,0x95077d2135021b0d,0x35021387d50b923e,0x95097d21350b9229,0xa50a7d21350b9237,0xa350b937a40b9230,0x3d95cb21375cb212,0x13c4080d1a955602,2]
set_option maxHeartbeats 0 in
theorem s7_I4x11 : LevelN true s7_T 4 s7_D4x11 := levelStep_fast (nl := 105) (nx := s7_X3) (decH s7_P4 66 [0x42d6071d29bbcb01,0x1d83d73d50b0d8ca,0x9f90ca79eb61d09b,0x9a01970719742d1e,0x9892ba0493b90d1,0x28028960c2879879,0x91d490720a993d89,1325]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_D4x12 : List (List Nat) := decS s7_W 32 [0x502171d350239755,0x56013c7d560b7d13,0xb923e7d50b923d7d,0x14b350b923f7d50,0x2d0213502102d556,0x208d1350218c557,0x94402d9756404915,0xd5502118d550491d,0x309502128d402182,0x13501359b1d59b01,0x21350ec1540238d,0x20d1544011a7548d,0xd019135021bb3950,0x26c350258d135a1,0xd13a550260d33956,0x2171d55020]
set_option maxHeartbeats 0 in
theorem s7_I4x12 : LevelN true s7_T 4 s7_D4x12 := levelStep_fast (nl := 105) (nx := s7_X3) (decH s7_P4 62 [0xc28892526c3952d,0xa4c094a259028898,0x5c70a3d43c6912db,0xc31df0d7aa30a08a,0x62d5939002d495c3,0xd22d49d93d99a510,0x6c191662d1ba81]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_D4x13 : List (List Nat) := decS s7_W 2 [0x13b0940213c55]
set_option maxHeartbeats 0 in
theorem s7_I4x13 : LevelN true s7_T 4 s7_D4x13 := levelStep_fast (nl := 105) (nx := s7_X3) (decH s7_P4 4 [0x59e1dc95]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_D4 : List (List Nat) := (((s7_D4x0 ++ (s7_D4x1 ++ s7_D4x2)) ++ ((s7_D4x3 ++ s7_D4x4) ++ (s7_D4x5 ++ s7_D4x6))) ++ ((s7_D4x7 ++ (s7_D4x8 ++ s7_D4x9)) ++ ((s7_D4x10 ++ s7_D4x11) ++ (s7_D4x12 ++ s7_D4x13))))
theorem s7_I4 : LevelN true s7_T 4 s7_D4 := (LevelN_append (LevelN_append (LevelN_append s7_I4x0 (LevelN_append s7_I4x1 s7_I4x2)) (LevelN_append (LevelN_append s7_I4x3 s7_I4x4) (LevelN_append s7_I4x5 s7_I4x6))) (LevelN_append (LevelN_append s7_I4x7 (LevelN_append s7_I4x8 s7_I4x9)) (LevelN_append (LevelN_append s7_I4x10 s7_I4x11) (LevelN_append s7_I4x12 s7_I4x13))))
def s7_X4 := toC16 s7_D4
set_option maxHeartbeats 0 in
theorem s7_N4 : 418 = s7_D4.length := by decide +kernel
def s7_P5 : List (List Nat) := [[0,1,2,3,5,4,7,6,8,9,10,19,12,16,11,13],[17,18,22,20,196,382,31,206,46,277,72,75,123,314,315,230],[358,246,261,360,391,272,293,47,199,173,122,260,287,80,132,142],[378,207,33,153,111,171,59,184,248,83,63,189,104,61,197,336],[87,64,250,66,383,82,68,138,96,105,130,144,341,201,139,160],[36,156,223,146,137,15,211,166,359,269,259,435,291,384,372,231],[356,267,255,374,251,413,297,273,288,410,392,367,279,115,35,191],[353,29,38,411,73,328,129,194,39,316,65,149,176,67,51,218],[30,40,169,236,334,159,88,317,44,145,439,60,71,337,57,98],[128,200,135,109,182,85,74,94,86,95,55,203,154,202,114,116],[117,69,121,84,432,120,103,92,56,78,112,249,322,179,323,124],[136,210,102,79,99,34,213,174,175,177,178,209,158,125,172,89],[340,162,147,148,150,151,193,192,165,163,97,134,238,164,186,167],[188,168,127,155,131,181,152,187,204,126,212,183,133,227,77,106],[219,346,217,214,342,364,376,352,70,446,320,215,220,431,304,441],[235,229,390,262,400,402,232,366,24,309,380,252,404,234,406,349],[318,395,247,385,388,241,242,379,243,244,295,393,434,282,442,327],[362,268,351,335,270,365,354,237,221,330,438,274,292,357,254,421],[283,300,284,310,386,389,307,278,266,425,245,280,302,276,299,407],[294,408,409,91,343,377,264,420,301,427,433,423,401,119,398,371],[426,436,373,394,355,275,290,253,49,50,108,326,141,157,170,190],[440,381,195,43,180,222,345,397,101,375,118,110,76,48,81,93],[53,303,312,54,107,100,143,52,333,140,62,37,161,41,42,45],[321,344,339,224,347,226,324,319,228,271,370,399,233,403,405,348],[305,239,240,369,443,437,361,289,422,285,415,416,308,263,281,296],[313,331,338,368,258,428,311,208,225,32,265,325,332,444,445,412],[424,414,396,429,298,286,363,387,350,205,198,58,113,417,306,418],[419,256,430,257,90,216,185,329]]
def s7_D5x0 : List (List Nat) := decS s7_W 32 [0x2137a760213f976,0x95021a9554024915,0x6c90213e9602291f,0x902291360213e9a9,0x213796022913a96c,0x30a6021379a96c90,0x9502130aa96c9021,0x760213f96964021a,0xf96c902155c90213,0x356602137a660213,0x2136082155c9021,0x6b602b2d1376a1d6,0x8235082135608213,0x20c135608213660,0x822913608213e96,0x82130a608213796]
set_option maxHeartbeats 0 in
theorem s7_I5x0 : LevelN true s7_T 5 s7_D5x0 := levelStep_fast (nl := 418) (nx := s7_X4) (decH s7_P5 295 [0x4b442d351014ffd1,0x10e629252d32900e,0xb9682d072d62d20e,0xea06064992d60649,0x2d82d9a2d81c9808,0xd089489285b2c2db,0xe2d0890896b189d2,0x330e512f2d357b89,0xd213d03d0135140e,0x160e030105050e23,0x33d01380e10170e5,0x3a0e43d490e54352,0xbe906263d53d6350,0xed9273d6269b268,0x329329283d53101b,0x2f9a3d0993d429ab,0xd09b3dab2bb0a091,0x3de3dd3d092092c3,0xeb53db10c0ecb12f,0x1f9010319319d0e,0x9fb71ae0e099901,0xc04d0925b091c0c8,0x942942933cfa14d2,0x99f0e091334d24d0,0x19db1a09909901e5,0x919219244d5c0c4c,0x93c21932a196c2a2,0xc3b2d53d01011931,0xb8c8c64d425254d7,0x990350101539c016,0x4ac74d35099ac0]) s7_cfg s7_I4 s7_N4 rfl (by decide +kernel)
def s7_D5x1 : List (List Nat) := decS s7_W 32 [0x3764082136408215,0xa360213ca50c2d21,0x2137608237508212,0x813a950821369608,0x21309760213aa50,0xb6025c135024c135,0xd660213096082132,0x2130979660213b1,0x213095640213096,0x9602136021369096,0x540217a54021f95c,0x502132b096021095,0x1350813f95da0213,0x2136c9402158b02,0x136b096013594c94,2]
set_option maxHeartbeats 0 in
theorem s7_I5x1 : LevelN true s7_T 5 s7_D5x1 := levelStep_fast (nl := 418) (nx := s7_X4) (decH s7_P5 347 [0x7262d8b7cc4c67bc,0xc1a097011e94d84d,0x21ea4d2731a0717d,0xd232510129434707,0x3d2c5c3db4d43d13,0x294e4d329d4dc4d9,0xc1ccc294b192a31e,0x1915d05d2af4d42e,0xd534399325d23193,0x21012ec5c35b8b35,0xd04d94d84da4d523,0x5d1294e4d25d3c45,0x5141ecb242dd3d35,0x1eeb285d75d5165d,0xd261e723a5d95d75,0x5300d23192fc1945,0x350690b5d3fc0b7c,0xa10d671e06106690,0x69d5dc5d381e6953,0xd53533a692e5d690,0x1920d3516d06d2f5,0x55d631931932c26d,0x46d06dc0649b936d,0xe9756d65d1506496,0xe173077910d70779,0x9863a6976d66d891,0xebb30d8296d86d80,0xb9b9131d2d6560a1,0xecb483df3d3a6d10,0xd5994991493493b1,0x4bdb3dc9956b99a6,0xdb6d510e9e915149,0x79579c1eeb452dc6,0xb4d7d6d220d40d75,0x1f90b97f9292d72,0xf6de6d5010153201,0x7d37d27d5917d07d,0x7d18d1e50dfa57d4,546854]) s7_cfg s7_I4 s7_N4 rfl (by decide +kernel)
def s7_D5x2 : List (List Nat) := decS s7_W 32 [0x440213a9640211a5,0x960212a309601913,0x229130960213e90,0x13097a502130a096,0x213a95660213a960,0x5402109560191350,0x60212a3f96601359,0xc90130950212a37a,0x213697a60213a976,0x18936a59a021350,0x502131c508a13395,0x9560218936ea0213,0x1395402189560233,0x12c3540218936402,0x59b021350213b402,1247545]
set_option maxHeartbeats 0 in
theorem s7_I5x2 : LevelN true s7_T 5 s7_D5x2 := levelStep_fast (nl := 418) (nx := s7_X4) (decH s7_P5 375 [0x77d0779e9f1ee1e7,0x9ea073d77987d7,0xda7d97d53d910101,0x7de7dd7d393c7db7,0xf4d360d0b39308df,0x474d00d3528d18d,0x9369364d58958951,0x910d7935369b6d46,0x15325c535338d7c6,0x58d48dd910135010,0xd02e98d88d78d68d,0xd5fa1b80d39a8d70,0x2e062b8d67680d60,0x2e3a887d40d90d61,0x8dc8d30b1b1932e2,0x29d19d09df8de8dd,0x2142ea0d50da0d59,0xc6d475d252e13510,0x40d39d5323535102,0x9b454d35353469bb,0x31049d85d262e1ec,0x96d86de5db8d67d5,0x935252f5dfc30101,0x339a9339b0d39d33,0xd5953559dc0d5395,0x72e43414e0dd0d35,0x69d34e3d3436d142,0x1b9da9d99d89d79d,0x3393394243c9d010,0x9195346cd9d19339,0x195901df0d82e195,0x99d89d676419370d,0x877d6396bc92e062,0xa2e70759e9d7674a,0x2d5911df0d90db2e,0x279d4a01015a0977,0x545456d1453c2e03,0x15f9d49d4542d2e4,0xd52ad1ad40ad5e2e,0x3e1f2e013ade9d59,0x35595594244ad500,0x3434ad40ad6945ad,0x30d90d59]) s7_cfg s7_I4 s7_N4 rfl (by decide +kernel)
def s7_D5x3 : List (List Nat) := decS s7_W 32 [0x2291e9560213ba6,0x8a29136028a13e96,0xa137960210a79502,0xc1d5028a130a6028,0x9155402133960213,0x2130d40213a35029,0x366213756212a350,0x4021d2d376602191,0x3ab5023ab4021e2d,0x1376022912a36021,0x9760212a37960229,0x210b354215402137,0x240d140213d1d50,0xd76050d134021375,0x5502103d350213f2,8849]
set_option maxHeartbeats 0 in
theorem s7_I5x3 : LevelN true s7_T 5 s7_D5x3 := levelStep_fast (nl := 418) (nx := s7_X4) (decH s7_P5 275 [0x53113e21d07ad6ad,0x48c049ad8948ad04,0xd105323e1aad031d,0x3e0dadcad89104ba,0x41ead418ad415893,0xec0dac41bd0bdfad,0x3bdc0d022bd35343,0x45bd1035353e04bd,0x12434d214243541,0xd2b2b1535a63e051,0xbd8bd66d7bd41d6b,0xd1414126a0280989,0xabdd5d4204345451,0x3e461d228dd4d421,0x2a29da8d200dbbd7,0x70d44d19a0d80d24,0xe83e4232141b314d,0xad42434104232393,0xdcbd410243424bdd,0x10fbdfbd61debddb,0xa0171d4cbd1cd0cd,0x5481d04043a5a1a4,0x2024354042cd2143,0x20218dc4d4024a5d,0xbd42429243294104,0x5424104025250cdd,0x810891014124524,0x6a02009]) s7_cfg s7_I4 s7_N4 rfl (by decide +kernel)
def s7_D5x4 : List (List Nat) := decS s7_W 32 [0x7b2136960210a55,0x50213a550260d135,0x9350213756029913,0x215402134a50818,0xb460213396021755,0xe969602113d4021b,0x6960229136960213,0x1d507b215502130a,0x3d95026c1350213e,0x21360270d135021,0x36a60213e96a67c6,0xa60213796a602291,0x13664021502130a6,0x9796602135966402,0x7607b212a3602136,504339]
set_option maxHeartbeats 0 in
theorem s7_I5x4 : LevelN true s7_T 5 s7_D5x4 := levelStep_fast (nl := 418) (nx := s7_X4) (decH s7_P5 316 [0x803cd09010191d01,0x21a3e021027a04cd,0xd2b2b123535cd24d,0xe8d3ec3e09b3e851,0x7cd76d6cd207a2e3,0x41d9cd91d91d18cd,0x2353bcda1dc5dacd,0x28a1014bcd010120,0x9d5ad5fbbc49c994,0x2120106a3946c54c,0xdb1d6ae2daad0353,0x12809821dcd23dcc,0x809828a8cd9bd06a,0xdecdab9ac1d1c29a,0xdd21193419fcd1a,0x2dd252116d1dd15d,0xcd231d1010431d10,0xd0135dd4dd103ddc,0xdf3e25c90217dd6d,0xad38dd057dd050d1,0x3e1d004e21d29dd6,0xdf1d46d0e1d21235,0x2353bdd95d2add02,0x14ef8d78d02d0cdd,0x53101534e1b1d24e,0x2537b44e05102ddd,0xa935a90a954edcd,0xaa2f0d4c3510564e,0x61ed0ed20dfddedd,0x237dc8d767e7d48d,0x20101ba010caaaba,0xdd7d3ed2ed02d2cd,0x931984e74e010127,0x1024ed0101b5d1b1,0x4e0494e02351071d,10]) s7_cfg s7_I4 s7_N4 rfl (by decide +kernel)
def s7_D5x5 : List (List Nat) := decS s7_W 32 [0x5cb0213508a137a5,0xb401390d4080d215,0x4b3402a0d135021d,0x602123d440491401,0x602138c502189379,0x2136b3960213ba69,0x502339750219c350,0x6022913396021eb3,0x5021895502137939,0x60218936b6021395,0x9602ac1550218935,0x213693960218936,0x213ba760213f1d5,0x132b3960218932b6,0x12a3ba6021ba5502,0x40217502]
set_option maxHeartbeats 0 in
theorem s7_I5x5 : LevelN true s7_T 5 s7_D5x5 := levelStep_fast (nl := 418) (nx := s7_X4) (decH s7_P5 327 [0xed79079079f9d535,0x10a0a037ed06ed5,0x913b4e21d49ed8ed,0x4ec4e09aed710910,0xcdebd43c9098a2dd,0x6dced05dbed2021,0xd25b0d25ded0101,0xeed434cd0bd0325b,0xd0ed49f4ee4e65dd,0xdea04905e60fd0fe,0xe43404041fd25212,0x47ad342fd040215,0x91010935e10225e,0x2d63d414104045cd,0x2593438d3459543c,0x1d22919429429229,0xd6d03d410459c1d1,0x26d4543934545b3d,0xe84103fd41fd1039,0x64aaed6cd7bd8145,0x9398fb39a9d8098,0xa4fd09109165e55e,0xd09593ad0980975,0xe8175e859c1d01d3,0x4a0101354acd3185,0xfda5e95e861816bd,0xcd0ddbed8a3d20a4,0xddced2ad5fdd9d5f,0xdb5e4010c9193191,0xdd104c5e05c905d1,0x2b9d62d5e629ed49,0x9cd014bdd7107e5e,0x5e20a012fd8dd051,0xaa676235108ed20f,0x6fdaa211dccda012,0x8a8fdfed9b7fd]) s7_cfg s7_I4 s7_N4 rfl (by decide +kernel)
def s7_D5x6 : List (List Nat) := decS s7_W 32 [0x34402137640210b5,0x21e956021550491,0x440217955a021354,0x13bc660213564021,0x13e9660213cc6602,0x1379660229136602,0x2130a6dc02135602,0x131a4013f96a560,0x1352136975602135,0x2155021ba7951b02,0x2918936602137640,0x50b9234033d21402,0xd402102d350b9213,0xb21360ec134021b0,1543]
set_option maxHeartbeats 0 in
theorem s7_I5x6 : LevelN true s7_T 5 s7_D5x6 := levelStep_fast (nl := 418) (nx := s7_X4) (decH s7_P5 340 [0xdedd03b21ca26760,0xd48a1010181d3b6f,0x2d03bfd0afd9fdad,0xcd8bd39fd2ed4931,0xa201d0c7a1012ba7,0xd8d0980908d58d89,0x12ca167109a257d,0x10dadacfdead1e1d,0x33d2bd02024ed22d,0x4012da1671015353,0x202026761bfd0fad,0x101ba0101abda1d0,0x8d68d1cdd47df7d0,0xd1022d16e06ea1de,0x97d103dd09d88ddf,0x7d010b1d261d0e6d,0xb7d01210222df6da,0x2424027a7a1bd07d,0x412ddeedefd05353,0x90a949a94917dc7d,0x9a97b4969da9ded4,0x12afd3ed7932d054,0x193190b324219010,0x9ad71d4bbd2425fa,0xddf2d242412caca1,0xfd50136e53526e3d,0x1d41d107ed10401c,0x2f1d081d8aba2675,0x232d00912d08d9f9,0x9c3fd450d60d9aaa,0xe46e6ed320303203,0xad2e0d3276e66e56,0x15ed35bd3bdcadb,0x2d0d32e0dd0d3201,0x6e05286e4546dd04,0x453cd055fdecd459,0xd1da6e5354ddefd]) s7_cfg s7_I4 s7_N4 rfl (by decide +kernel)
def s7_D5x7 : List (List Nat) := decS s7_W 4 [0x9564011a44021d95,0x60213fc602133]
set_option maxHeartbeats 0 in
theorem s7_I5x7 : LevelN true s7_T 5 s7_D5x7 := levelStep_fast (nl := 418) (nx := s7_X4) (decH s7_P5 40 [0xdfdd03b21da26760,0x6e7f1d0fd82d3b7f,0xed79ea079d6ec6eb,0x135e6e132d08fd1,0x19d98ddfd05a1]) s7_cfg s7_I4 s7_N4 rfl (by decide +kernel)
def s7_D5 : List (List Nat) := (((s7_D5x0 ++ s7_D5x1) ++ (s7_D5x2 ++ s7_D5x3)) ++ ((s7_D5x4 ++ s7_D5x5) ++ (s7_D5x6 ++ s7_D5x7)))
theorem s7_I5 : LevelN true s7_T 5 s7_D5 := (LevelN_append (LevelN_append (LevelN_append s7_I5x0 s7_I5x1) (LevelN_append s7_I5x2 s7_I5x3)) (LevelN_append (LevelN_append s7_I5x4 s7_I5x5) (LevelN_append s7_I5x6 s7_I5x7)))
def s7_X5 := toC16 s7_D5
set_option maxHeartbeats 0 in
theorem s7_N5 : 228 = s7_D5.length := by decide +kernel
def s7_P6 : List (List Nat) := [[2,3,4,0,1,5,243,148,244,138,34,36,38,40,90,89],[48,45,108,81,44,57,58,59,60,87,52,62,61,53,49,74],[163,65,55,54,67,66,68,69,33,82,106,46,29,43,237,83],[100,107,47,30,110,189,97,98,77,99,92,78,104,79,84,85],[124,96,75,71,80,35,37,39,41,94,42,102,32,101,109,126],[225,232,170,127,179,156,245,205,144,233,145,171,128,180,129,242],[227,198,206,146,234,147,186,130,181,157,236,172,131,182,113,165],[209,201,173,218,210,255,229,162,187,219,152,137,239,188,215,222],[220,166,203,240,228,207,208,224,158,200,212,213,216,217,252,112],[120,118,116,125,133,119,167,117,184,183,204,64,70,72,114,86],[73,121,88,111,56,202,241,164,226,251,195,235,246,141,248,247],[143,142,159,132,161,135,151,136,153,192,140,154,63,51,134,160],[191,211,193,168,177,150,249,174,214,197,169,194,155,115,175,199],[190,250,122,123,230,178,231,256,139,103,95,50,76,185,105,91],[221,253,31,196,93,254,149,176,223,238]]
def s7_D6 : List (List Nat) := decS s7_W 26 [0xf95082135c902135,0x1309502137a50213,0x213e950213a9502,0xa502137950229135,0x36b5028a13502130,0x212a35021355021,0x1369502154021375,0x7b213502132b502,0xa5021893502136a5,0x213502133950213b,0x4021354021460]
set_option maxHeartbeats 0 in
theorem s7_I6 : LevelN true s7_T 6 s7_D6 := levelStep_fast (nl := 228) (nx := s7_X5) (decH s7_P6 627 [0x7969590249392919,0xd2b9a90992324289,0xf9e9d9c912025d15,0x5a4a3a2a1a32420a,0xcabaaa9a8a17a26a,0x5d45d435d20ea2da,0xa10b41fa4065d15,0x5d75d45b4b3b2b1b,0x8b7b26b424095d28,0xd1214131cbbbab9b,0x1c7b10cfbebdb0a5,0x9c8c7c6c5c4c3c2c,0xc5db5d141399bcac,0xd00d01fcecdccc2,0xd40d0ea130d20d1,0xd40d5d4142434015,0x90d80ddbc9570d60,0xfa60d3b0dcc19a0d,0xdebe0dd9d0d4c0d,0x3231321d11d01df,0x3441ddc2931de5d3,0x61d51d40f5d41424,0xa1dfb91de981d71d,0xec39e1dd1dc1db1d,0x316d1306d2343f1d,0xcf9502d51d3026d,0x42dfc4932d22d12d,0xd13132de1d31da0d,0x66d56d0cb46d1436,0x40101052d186d76d,0x404142a6d96d62d,0x6db6d41c82d1a72d,0x92d02dc0d434142c,0x4cc2d4ab2d076a2d,0xd6d0320d79e2dd2d,0x2d1ba1df0d5e6d04,0x10f6d213d003d8bf,0xd4523d08c8a5007d,0x237d150427d35317,0x11d533d098147d25,0x3d053dab43d3bc1d,0xdcaba583de2d73d6,0x50db9a3d0980ac93,0xd7687d77d67d57d4,0xe3d05cd3d5ac3db3,0x7d4097d330d8983d,0xd21d90d010233d0a,0xd04dbbf3d4b22dd1,0xb3d3a3dbc24dda14,0x34d0303132c7db7d,0x7d292d3236c44d6a,0xf3d43d54df2de7dd,0x218d4208d32f7d30,0xf1d41db0d038d28d,0x3102064d205b242d,0x4d72d181dd0d5141,0xd1234dc3db2d84d7,0x4d114d94d57a1048,0x1d3078d168d58d36,0x53da4d03d1a2d316,0x21298d4288d3204d,0xd82d291de0d50a8d,0x7c44dd3dc2dc4db4,0x2d224d93de4dd4d5,0xd2b12db1d01d80d5,0x2d05df4d0a4d9b54,0x4d8d3c8d4b8de3dd,0x4dd4daa9a94d3e8d,0xd40da909823d09ce,0x39d229d19d09d1f8,0x913d869d59d249d1,0xd05d03cc4d3a84d0,0xd10d69089d379d73,0x62d6c9db9d3a9d99,0xd76306b0b71d70d7,0x63df4d02cb4d2a74,0x31300d590e9dd9d3,0x40ad32f9d]) s7_cfg s7_I5 s7_N5 rfl (by decide +kernel)
def s7_X6 := toC16 s7_D6
set_option maxHeartbeats 0 in
theorem s7_N6 : 26 = s7_D6.length := by decide +kernel
def s7_P7 : List (List Nat) := [[35,36,37,38,31,47,32,50,40,54,53,41,44,46,49,30],[51,33,42,52,43,45,39,29,34,48]]
def s7_D7 : List (List Nat) := decS s7_W 1 [8500]
set_option maxHeartbeats 0 in
theorem s7_I7 : LevelN true s7_T 7 s7_D7 := levelStep_fast (nl := 26) (nx := s7_X6) (decH s7_P7 26 [0x9291909876543210,0x9a99989796959493,0xaf9e9d9c9b]) s7_cfg s7_I6 s7_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_I7 (by decide +kernel)
def s8_T : Nat := 0xf36fe000f36fe
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x5555555555555555,8,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s8_y0 : SliceProp true s8_R s8_T (0x5555555555555555,8,[1,2,3,4],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
theorem s8_Y : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_y0,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5,6,7,9,10,12,13,16,17,18,19],[0,8,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Y (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,64,128,512,1024,4096,8192,65536,131072,262144,524288]
def s8_QM : List Nat := [1,256,2048,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s8_PM s8_QM (toC16 s8_t.cuts) (toC16 (s8_t.kws.map mkKwM)) := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s8_P8 : List (List Nat) := [[0]]
def s8_D8 : List (List Nat) := decS s8_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s8_I8 : LevelN true s8_T 8 s8_D8 := levelStep_fast (nl := 0) (nx := []) (decH s8_P8 1 [0]) s8_cfg (LevelN_nil true s8_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_I8 (by decide +kernel)
def s9_T : Nat := 0x31aba00031aba
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13),(4,0,16)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x3333333333333333,8,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s9_y0 : SliceProp true s9_R s9_T (0x3333333333333333,8,[0,2,3,4],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
theorem s9_Y : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_y0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4,5,7,9,11,12,16,17],[0,2,6,8,10,13,14,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Y (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,32,128,512,2048,4096,65536,131072]
def s9_QM : List Nat := [1,4,64,256,1024,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff s9_PM s9_QM (toC16 s9_t.cuts) (toC16 (s9_t.kws.map mkKwM)) := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s9_P8 : List (List Nat) := [[0]]
def s9_D8 : List (List Nat) := decS s9_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s9_I8 : LevelN true s9_T 8 s9_D8 := levelStep_fast (nl := 0) (nx := []) (decH s9_P8 1 [0]) s9_cfg (LevelN_nil true s9_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_I8 (by decide +kernel)
def s10_T : Nat := 0x6fe06fe06fe06fe
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x5555555555555555,3,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s10_y0 : SliceProp true s10_R s10_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y1 : SliceProp true s10_R s10_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y2 : SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y3 : SliceProp true s10_R s10_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s10_B s1_B s1_L (by decide +kernel)
theorem s10_Y : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_y0,s10_y1,s10_y2,s10_y3,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Y (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s10_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff s10_PM s10_QM (toC16 s10_t.cuts) (toC16 (s10_t.kws.map mkKwM)) := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xeeeeeeeeeeeeeeee]]
def s10_P4 : List (List Nat) := [[0]]
def s10_D4 : List (List Nat) := decS s10_W 1 [3293445]
set_option maxHeartbeats 0 in
theorem s10_I4 : LevelN true s10_T 4 s10_D4 := levelStep_fast (nl := 0) (nx := []) (decH s10_P4 1 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_X4 := toC16 s10_D4
set_option maxHeartbeats 0 in
theorem s10_N4 : 1 = s10_D4.length := by decide +kernel
def s10_P5 : List (List Nat) := [[2,3,0,4,1]]
def s10_D5 : List (List Nat) := decS s10_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s10_I5 : LevelN true s10_T 5 s10_D5 := levelStep_fast (nl := 1) (nx := s10_X4) (decH s10_P5 7 [16843826]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_I5 (by decide +kernel)
def s11_T : Nat := 0xacacacacacacacac
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Y (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,128]
def s11_QM : List Nat := [1,2,16,64]
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM (toC16 s11_t.cuts) (toC16 (s11_t.kws.map mkKwM)) := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s11_P2 : List (List Nat) := []
def s11_D2 : List (List Nat) := decS s11_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s11_I2 : LevelN true s11_T 2 s11_D2 := levelStep_fast (nl := 0) (nx := []) (decH s11_P2 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_I2 (by decide +kernel)
def s12_T : Nat := 0xeaeceaeceaeceaec
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s12_y0 : SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
theorem s12_Y : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_y0,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Y (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,512,2048,8192,16384,32768]
def s12_QM : List Nat := [1,2,16,256,1024,4096]
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s12_PM s12_QM (toC16 s12_t.cuts) (toC16 (s12_t.kws.map mkKwM)) := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s12_P4 : List (List Nat) := [[0]]
def s12_D4 : List (List Nat) := decS s12_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s12_I4 : LevelN true s12_T 4 s12_D4 := levelStep_fast (nl := 0) (nx := []) (decH s12_P4 1 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_I4 (by decide +kernel)
def s13_T : Nat := 0x2e002e002e002e
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Y (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32]
def s13_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s13_PM s13_QM (toC16 s13_t.cuts) (toC16 (s13_t.kws.map mkKwM)) := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s13_P3 : List (List Nat) := []
def s13_D3 : List (List Nat) := decS s13_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s13_I3 : LevelN true s13_T 3 s13_D3 := levelStep_fast (nl := 0) (nx := []) (decH s13_P3 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_I3 (by decide +kernel)
def s14_T : Nat := 0x1a001a001a001a
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s14_y0 : SliceProp true s14_R s14_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
theorem s14_Y : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_y0,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Y (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16]
def s14_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 8191 3 13 8192 67117057 0x7fffffffff s14_PM s14_QM (toC16 s14_t.cuts) (toC16 (s14_t.kws.map mkKwM)) := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P4 : List (List Nat) := [[0]]
def s14_D4 : List (List Nat) := decS s14_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := levelStep_fast (nl := 0) (nx := []) (decH s14_P4 1 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_I4 (by decide +kernel)
def s15_T : Nat := 0xafe0afe0afe0afe
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := []
theorem s15_Y : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Y (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s15_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff s15_PM s15_QM (toC16 s15_t.cuts) (toC16 (s15_t.kws.map mkKwM)) := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P3 : List (List Nat) := []
def s15_D3 : List (List Nat) := decS s15_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s15_I3 : LevelN true s15_T 3 s15_D3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_I3 (by decide +kernel)
def s16_T : Nat := 0x3aa03aa03aa03aa
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x3333333333333333,3,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s16_y0 : SliceProp true s16_R s16_T (0x3333333333333333,3,[0,3,2],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
theorem s16_Y : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_y0,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Y (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,128,256,512]
def s16_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s16_PM s16_QM (toC16 s16_t.cuts) (toC16 (s16_t.kws.map mkKwM)) := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P3 : List (List Nat) := [[0]]
def s16_D3 : List (List Nat) := decS s16_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s16_I3 : LevelN true s16_T 3 s16_D3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P3 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_I3 (by decide +kernel)
def s17_T : Nat := 0x1aba1aba1aba1aba
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s17_y0 : SliceProp true s17_R s17_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
theorem s17_Y : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_y0,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Y (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,128,512,2048,4096]
def s17_QM : List Nat := [1,4,64,256,1024,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s17_PM s17_QM (toC16 s17_t.cuts) (toC16 (s17_t.kws.map mkKwM)) := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s17_P4 : List (List Nat) := [[0]]
def s17_D4 : List (List Nat) := decS s17_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s17_I4 : LevelN true s17_T 4 s17_D4 := levelStep_fast (nl := 0) (nx := []) (decH s17_P4 1 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_I4 (by decide +kernel)
def s18_T : Nat := 0xeac8eac8eac8eac8
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := []
theorem s18_Y : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Y (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s18_QM : List Nat := [1,2,4,16,32,256,1024,4096]
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff s18_PM s18_QM (toC16 s18_t.cuts) (toC16 (s18_t.kws.map mkKwM)) := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P3 : List (List Nat) := []
def s18_D3 : List (List Nat) := decS s18_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s18_I3 : LevelN true s18_T 3 s18_D3 := levelStep_fast (nl := 0) (nx := []) (decH s18_P3 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_I3 (by decide +kernel)
def s19_T : Nat := 0xf26ae000f26ae
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11),(4,0,16)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,6,[0,1,4,3],false),(0xcccccccccccccccc,5,[3,2,4,0],true),(0xff000000ff00,4,[0,2,1],false),(0x5555555555555555,4,[1,4,3,2],false),(0xff00ff00ff00ff00,5,[0,2,1,4],false),(0xff00ff00ff00ff,4,[0,1,4,2],false),(0x3333333333333333,4,[0,2,3,4],false),(0xffff0000ffff,5,[0,2,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[3,4,2,1],true),(0x505050505050505,3,[1,4,3],false),(0xcccc0000cccc,3,[3,2,0],true)]
set_option maxHeartbeats 0 in
theorem s19_y0 : SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,6,[0,1,4,3],false) := mkSlice (w := 0) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y1 : SliceProp true s19_R s19_T (0xcccccccccccccccc,5,[3,2,4,0],true) := mkSlice (w := 2) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y2 : SliceProp true s19_R s19_T (0xff000000ff00,4,[0,2,1],false) := mkSlice (w := 8) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y3 : SliceProp true s19_R s19_T (0x5555555555555555,4,[1,4,3,2],false) := mkSlice (w := 0) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y4 : SliceProp true s19_R s19_T (0xff00ff00ff00ff00,5,[0,2,1,4],false) := mkSlice (w := 8) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y5 : SliceProp true s19_R s19_T (0xff00ff00ff00ff,4,[0,1,4,2],false) := mkSlice (w := 0) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y6 : SliceProp true s19_R s19_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y7 : SliceProp true s19_R s19_T (0xffff0000ffff,5,[0,2,1,3],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y8 : SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,4,[3,4,2,1],true) := mkSlice (w := 1) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y9 : SliceProp true s19_R s19_T (0x505050505050505,3,[1,4,3],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y10 : SliceProp true s19_R s19_T (0xcccc0000cccc,3,[3,2,0],true) := mkSlice (w := 2) s19_B s11_B s11_L (by decide +kernel)
theorem s19_Y : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_y0,s19_y1,s19_y2,s19_y3,s19_y4,s19_y5,s19_y6,s19_y7,s19_y8,s19_y9,s19_y10,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(2,[]),(1,[]),(3,[]),(8,[]),(5,[]),(0,[]),(7,[]),(4,[]),(0,[(1,0,2)]),(9,[]),(2,[(1,0,1)]),(1,[(3,2,3)]),(1,[(1,2,3)]),(10,[]),(0,[(0,1,3)]),(0,[(1,1,2)]),(0,[(2,0,2)]),(0,[(2,1,2)]),(0,[(2,0,2),(1,0,2)]),(0,[(1,0,2),(0,3,4)]),(0,[(3,0,3)]),(0,[(0,0,3)]),(0,[(3,0,1)]),(0,[(0,0,1)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,7,9,10,13,16,17,18,19],[0,4,6,8,11,12,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Y (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,128,512,1024,8192,65536,131072,262144,524288]
def s19_QM : List Nat := [1,16,64,256,2048,4096,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 25 25 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s19_PM s19_QM (toC16 s19_t.cuts) (toC16 (s19_t.kws.map mkKwM)) := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xffff0000ffff0000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xffffaaaaffffaaaa,0xaaaa0000aaaa,0xff00aa00ff00aa00,0xcccc0000cccc,0x8888888888888888,0x4444444444444444,0xf0f0fafaf0f0fafa,0xaa00aa00aa00aa00,0xffffccccffffcccc,0xcc00cc00cc00cc00,0x5500550055005500],[0xcccc4444cccc4444,0xcccc8888cccc8888,0xffff4444ffff4444,0xfaf0faf0faf0faf0,0xffff8888ffff8888,0xf0f04040f0f0404,0xfff0faf0fff0faf0]]
def s19_P4 : List (List Nat) := []
def s19_D4 : List (List Nat) := decS s19_W 2 [0x50d97150214c95]
set_option maxHeartbeats 0 in
theorem s19_I4 : LevelN true s19_T 4 s19_D4 := levelStep_fast (nl := 0) (nx := []) (decH s19_P4 0 []) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_X4 := toC16 s19_D4
set_option maxHeartbeats 0 in
theorem s19_N4 : 2 = s19_D4.length := by decide +kernel
def s19_P5 : List (List Nat) := [[11,4,1,10,7,0,3,5,6,25,19,9,2,8,26,20]]
def s19_D5 : List (List Nat) := decS s19_W 12 [0x5023189602317966,0x6652316599023146,0x14602a9145023119,0x29165073145b9023,0x5073155023109602,2265413]
set_option maxHeartbeats 0 in
theorem s19_I5 : LevelN true s19_T 5 s19_D5 := levelStep_fast (nl := 2) (nx := s19_X4) (decH s19_P5 29 [0x5296011960984541,0x2695923037249739,769]) s19_cfg s19_I4 s19_N4 rfl (by decide +kernel)
def s19_X5 := toC16 s19_D5
set_option maxHeartbeats 0 in
theorem s19_N5 : 12 = s19_D5.length := by decide +kernel
def s19_P6 : List (List Nat) := [[0,1,2,14,4,10,3,28,9,12,17,15,13,22,16,29],[8,5,7,34,18,30,25,33,36,6,24,31,23,27,21,26],[35,32]]
def s19_D6 : List (List Nat) := decS s19_W 12 [0x4502316502314396,0x4860231594649023,0x1409602314660231,0x2348502314196023,0x6502315023146960,5251860]
set_option maxHeartbeats 0 in
theorem s19_I6 : LevelN true s19_T 6 s19_D6 := levelStep_fast (nl := 12) (nx := s19_X5) (decH s19_P6 172 [0x1491616c94960261,0x1911971e919d9096,0x6402121259121591,0x2910129102901020,0x303030303030301,0x9500952303030303,0x15156909515150af,0x2992a0897901a057,0x97903a0202026a90,0x302069420994a08,0x145a40241b921b93,0x977a1813946a1814,0x183940714184394a,268452]) s19_cfg s19_I5 s19_N5 rfl (by decide +kernel)
def s19_X6 := toC16 s19_D6
set_option maxHeartbeats 0 in
theorem s19_N6 : 12 = s19_D6.length := by decide +kernel
def s19_P7 : List (List Nat) := [[1,2,6,31,32,25,34,36,35,30,26,28,27,29,33]]
def s19_D7 : List (List Nat) := decS s19_W 1 [143685]
set_option maxHeartbeats 0 in
theorem s19_I7 : LevelN true s19_T 7 s19_D7 := levelStep_fast (nl := 12) (nx := s19_X6) (decH s19_P7 22 [0x2921909876052413,0x25949391010]) s19_cfg s19_I6 s19_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_I7 (by decide +kernel)
def s20_T : Nat := 0xa8eca8eca8eca8ec
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := []
theorem s20_Y : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Y (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s20_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff s20_PM s20_QM (toC16 s20_t.cuts) (toC16 (s20_t.kws.map mkKwM)) := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s20_P3 : List (List Nat) := []
def s20_D3 : List (List Nat) := decS s20_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s20_I3 : LevelN true s20_T 3 s20_D3 := levelStep_fast (nl := 0) (nx := []) (decH s20_P3 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_I3 (by decide +kernel)
def s21_T : Nat := 0xeeeafcf8eeeafcf8
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,2,1,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0x3300330033003300,3,[0,2,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s21_y0 : SliceProp true s21_R s21_T (0xff00ff00ff00ff,5,[0,2,1,4],false) := mkSlice (w := 0) s21_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_y1 : SliceProp true s21_R s21_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_y2 : SliceProp true s21_R s21_T (0x3300330033003300,3,[0,2,4],false) := mkSlice (w := 8) s21_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_y3 : SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s21_B s18_B s18_L (by decide +kernel)
theorem s21_Y : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨s21_y0,s21_y1,s21_y2,s21_y3,by simp⟩
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(3,[]),(0,[(1,2,3)]),(0,[(3,2,3)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,4,5,6,7,10,11,12,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,8,9,16,18,20,24,28])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Y (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,0x8000000,0x20000000,0x40000000,0x80000000]
def s21_QM : List Nat := [1,2,4,256,512,65536,262144,1048576,16777216,0x10000000]
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 6 6 1023 22 10 1024 0x40100401004010040100401004010040100401004010040100401 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff s21_PM s21_QM (toC16 s21_t.cuts) (toC16 (s21_t.kws.map mkKwM)) := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffccccffffcccc,0x3333000033330000,0xffaaffaaffaaffaa,0x5555000055550000,0xeeeeeeeeeeeeeeee,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0,0xfffff0f0fffff0f0,0x5555444455554444,0xf3f3f0f0f3f3f0f0,0xfafafafafafafafa],[0xf0f00000f0f0000,0xcc00cc00cc00cc,0xffffaaaaffffaaaa,0xfafa0000fafa0000,0xfafa0000fafa,0xaaeeaaeeaaeeaaee,0x5550555055505550,0xaaaa8888aaaa8888,0xf0a0f0a0f0a0f0a,0xc0c0f0f0c0c0f0f0,0xf0fcf0fcf0fcf0fc]]
def s21_P4 : List (List Nat) := [[0]]
def s21_D4 : List (List Nat) := decS s21_W 17 [0x853201b953a92015,0x2091553204954720,0x420c915435901553,0x6543204954201d95,0x1f955320e9535901,0x192165300a165420,0x3942901541a20153,5448037]
set_option maxHeartbeats 0 in
theorem s21_I4 : LevelN true s21_T 4 s21_D4 := levelStep_fast (nl := 0) (nx := []) (decH s21_P4 1 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_X4 := toC16 s21_D4
set_option maxHeartbeats 0 in
theorem s21_N4 : 17 = s21_D4.length := by decide +kernel
def s21_P5 : List (List Nat) := [[0,2,22,1,5,8,10,4,19,3,21,17,6,7,16,9],[12,20,15,18,14,13,11]]
def s21_D5 : List (List Nat) := decS s21_W 14 [0x9643692016472015,0x186532015432017,0x3201654201895432,0x9943201643209016,0x5543201643192016,0x6639432016429201,274945]
set_option maxHeartbeats 0 in
theorem s21_I5 : LevelN true s21_T 5 s21_D5 := levelStep_fast (nl := 17) (nx := s21_X4) (decH s21_P5 53 [0x7064939129053030,0x9928979507206959,0x30180160408404a9,0x190919009c9012b9,135385]) s21_cfg s21_I4 s21_N4 rfl (by decide +kernel)
def s21_X5 := toC16 s21_D5
set_option maxHeartbeats 0 in
theorem s21_N5 : 14 = s21_D5.length := by decide +kernel
def s21_P6 : List (List Nat) := [[2,1,0,3,13,7,6,14,10,15,11,16,9,19,12,17],[18,8]]
def s21_D6 : List (List Nat) := decS s21_W 1 [4399125]
set_option maxHeartbeats 0 in
theorem s21_I6 : LevelN true s21_T 6 s21_D6 := levelStep_fast (nl := 14) (nx := s21_X5) (decH s21_P6 27 [0x309287160351241,0x9369059493929219,2199]) s21_cfg s21_I5 s21_N5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_I6 (by decide +kernel)
def s22_T : Nat := 0x3ae03ae03ae03ae
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x5555555555555555,4,[1,3,2],false),(0x3333333333333333,3,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s22_y0 : SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_y1 : SliceProp true s22_R s22_T (0x5555555555555555,4,[1,3,2],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_y2 : SliceProp true s22_R s22_T (0x3333333333333333,3,[0,3,2],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
theorem s22_Y : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨s22_y0,s22_y1,s22_y2,by simp⟩
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(1,0,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Y (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,128,256,512]
def s22_QM : List Nat := [1,16,64,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff s22_PM s22_QM (toC16 s22_t.cuts) (toC16 (s22_t.kws.map mkKwM)) := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xffccffccffccffcc,0x3300330033003300,0xffaaffaaffaaffaa,0xbbaabbaabbaabbaa,0xf0c0f0c0f0c0f0c]]
def s22_P3 : List (List Nat) := []
def s22_D3 : List (List Nat) := decS s22_W 2 [0x1038412074]
set_option maxHeartbeats 0 in
theorem s22_I3 : LevelN true s22_T 3 s22_D3 := levelStep_fast (nl := 0) (nx := []) (decH s22_P3 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_X3 := toC16 s22_D3
set_option maxHeartbeats 0 in
theorem s22_N3 : 2 = s22_D3.length := by decide +kernel
def s22_P4 : List (List Nat) := [[0,1,5,4,3]]
def s22_D4 : List (List Nat) := decS s22_W 3 [0x1204120355412035,6]
set_option maxHeartbeats 0 in
theorem s22_I4 : LevelN true s22_T 4 s22_D4 := levelStep_fast (nl := 2) (nx := s22_X3) (decH s22_P4 6 [262945]) s22_cfg s22_I3 s22_N3 rfl (by decide +kernel)
def s22_X4 := toC16 s22_D4
set_option maxHeartbeats 0 in
theorem s22_N4 : 3 = s22_D4.length := by decide +kernel
def s22_P5 : List (List Nat) := [[1,0,6,2,4,5]]
def s22_D5 : List (List Nat) := decS s22_W 1 [73780]
set_option maxHeartbeats 0 in
theorem s22_I5 : LevelN true s22_T 5 s22_D5 := levelStep_fast (nl := 3) (nx := s22_X4) (decH s22_P5 7 [5517345]) s22_cfg s22_I4 s22_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_I5 (by decide +kernel)
def s23_T : Nat := 0xfaafe000faafe
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s23_y0 : SliceProp true s23_R s23_T (0x3333333333333333,6,[0,2,3,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
theorem s23_Y : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨s23_y0,by simp⟩
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,4,5,6,7,9,11,13,15,16,17,18,19],[0,8,10,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Y (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,16,32,64,128,512,2048,8192,32768,65536,131072,262144,524288]
def s23_QM : List Nat := [1,256,1024,4096,16384,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s23_PM s23_QM (toC16 s23_t.cuts) (toC16 (s23_t.kws.map mkKwM)) := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s23_P6 : List (List Nat) := [[0]]
def s23_D6 : List (List Nat) := decS s23_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s23_I6 : LevelN true s23_T 6 s23_D6 := levelStep_fast (nl := 0) (nx := []) (decH s23_P6 1 [0]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_I6 (by decide +kernel)
def s24_T : Nat := 0xeae8eae8eae8eae8
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s24_y0 : SliceProp true s24_R s24_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
theorem s24_Y : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨s24_y0,by simp⟩
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Y (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s24_QM : List Nat := [1,2,4,16,256,1024,4096]
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff s24_PM s24_QM (toC16 s24_t.cuts) (toC16 (s24_t.kws.map mkKwM)) := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s24_P4 : List (List Nat) := [[0]]
def s24_D4 : List (List Nat) := decS s24_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s24_I4 : LevelN true s24_T 4 s24_D4 := levelStep_fast (nl := 0) (nx := []) (decH s24_P4 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_I4 (by decide +kernel)
def s25_T : Nat := 0xeeeaece8eeeaece8
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s25_y0 : SliceProp true s25_R s25_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
theorem s25_Y : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨s25_y0,by simp⟩
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,5,6,7,10,11,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,4,8,9,12,16,18,20,24,28])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Y (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,32,64,128,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,0x8000000,0x20000000,0x40000000,0x80000000]
def s25_QM : List Nat := [1,2,4,16,256,512,4096,65536,262144,1048576,16777216,0x10000000]
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s25_PM s25_QM (toC16 s25_t.cuts) (toC16 (s25_t.kws.map mkKwM)) := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s25_P5 : List (List Nat) := [[0]]
def s25_D5 : List (List Nat) := decS s25_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s25_I5 : LevelN true s25_T 5 s25_D5 := levelStep_fast (nl := 0) (nx := []) (decH s25_P5 1 [0]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_I5 (by decide +kernel)
def s26_T : Nat := 0x256025602560256
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s26_y0 : SliceProp true s26_R s26_T (0x3333333333333333,4,[0,3,2],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
theorem s26_Y : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨s26_y0,by simp⟩
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Y (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,16,64,512]
def s26_QM : List Nat := [1,8,32,128,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff s26_PM s26_QM (toC16 s26_t.cuts) (toC16 (s26_t.kws.map mkKwM)) := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s26_P4 : List (List Nat) := [[0]]
def s26_D4 : List (List Nat) := decS s26_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s26_I4 : LevelN true s26_T 4 s26_D4 := levelStep_fast (nl := 0) (nx := []) (decH s26_P4 1 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_I4 (by decide +kernel)
def s27_T : Nat := 0x3ee000003ee
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8),(4,1,17)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0x5555555555555555,5,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s27_y0 : SliceProp true s27_R s27_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s27_B s14_B s14_L (by decide +kernel)
theorem s27_Y : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨s27_y0,by simp⟩
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Y (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,32,64,128,256,512]
def s27_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff s27_PM s27_QM (toC16 s27_t.cuts) (toC16 (s27_t.kws.map mkKwM)) := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s27_P5 : List (List Nat) := [[0]]
def s27_D5 : List (List Nat) := decS s27_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s27_I5 : LevelN true s27_T 5 s27_D5 := levelStep_fast (nl := 0) (nx := []) (decH s27_P5 1 [0]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_I5 (by decide +kernel)
def s28_T : Nat := 0x3ee03ee03ee03ee
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s28_y0 : SliceProp true s28_R s28_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
theorem s28_Y : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨s28_y0,by simp⟩
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Y (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,32,64,128,256,512]
def s28_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s28_PM s28_QM (toC16 s28_t.cuts) (toC16 (s28_t.kws.map mkKwM)) := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s28_P4 : List (List Nat) := [[0]]
def s28_D4 : List (List Nat) := decS s28_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s28_I4 : LevelN true s28_T 4 s28_D4 := levelStep_fast (nl := 0) (nx := []) (decH s28_P4 1 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_I4 (by decide +kernel)
def s29_T : Nat := 0x3e003e003e003e
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s29_y0 : SliceProp true s29_R s29_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s29_B s1_B s1_L (by decide +kernel)
theorem s29_Y : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨s29_y0,by simp⟩
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Y (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,16,32]
def s29_QM : List Nat := [1,64,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff s29_PM s29_QM (toC16 s29_t.cuts) (toC16 (s29_t.kws.map mkKwM)) := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s29_P4 : List (List Nat) := [[0]]
def s29_D4 : List (List Nat) := decS s29_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s29_I4 : LevelN true s29_T 4 s29_D4 := levelStep_fast (nl := 0) (nx := []) (decH s29_P4 1 [0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_I4 (by decide +kernel)
def s30_T : Nat := 0xffe0ffe0ffe0ffe
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s30_y0 : SliceProp true s30_R s30_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
theorem s30_Y : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨s30_y0,by simp⟩
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Y (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s30_QM : List Nat := [1,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s30_PM s30_QM (toC16 s30_t.cuts) (toC16 (s30_t.kws.map mkKwM)) := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s30_P4 : List (List Nat) := [[0]]
def s30_D4 : List (List Nat) := decS s30_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s30_I4 : LevelN true s30_T 4 s30_D4 := levelStep_fast (nl := 0) (nx := []) (decH s30_P4 1 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_I4 (by decide +kernel)
def s31_T : Nat := 0xeefaeefaeefaeefa
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := []
theorem s31_Y : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Y (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s31_QM : List Nat := [1,4,256,4096]
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s31_PM s31_QM (toC16 s31_t.cuts) (toC16 (s31_t.kws.map mkKwM)) := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s31_P3 : List (List Nat) := []
def s31_D3 : List (List Nat) := decS s31_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s31_I3 : LevelN true s31_T 3 s31_D3 := levelStep_fast (nl := 0) (nx := []) (decH s31_P3 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_I3 (by decide +kernel)
def s32_T : Nat := 0x1efe1efe1efe1efe
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s32_y0 : SliceProp true s32_R s32_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s32_B s3_B s3_L (by decide +kernel)
theorem s32_Y : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨s32_y0,by simp⟩
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Y (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096]
def s32_QM : List Nat := [1,256,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s32_PM s32_QM (toC16 s32_t.cuts) (toC16 (s32_t.kws.map mkKwM)) := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s32_P4 : List (List Nat) := [[0]]
def s32_D4 : List (List Nat) := decS s32_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s32_I4 : LevelN true s32_T 4 s32_D4 := levelStep_fast (nl := 0) (nx := []) (decH s32_P4 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_I4 (by decide +kernel)
def stop_T : Nat := 0x11dd00551cdc
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,6,14),(4,0,16),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x5555555555555555,9,[2,1,5,3,4],false),(0xf0f0f0f0f0f0f0f,9,[1,0,5,3,4],false),(0xffffffff,8,[1,2,0,3,4],false),(0xf0f0f0f0f0f0f0f0,7,[3,4,0,5,1],true),(0xff00ff00ff00ff,7,[1,2,5,0,4],false),(0xcccccccccccccccc,6,[3,4,5,0,2],true),(0xff000000ff00,5,[1,2,5,0],false),(0x3333333333333333,6,[2,5,3,4,0],false),(0x11001100110011,4,[2,4,5],false),(65280,4,[1,0,2],false),(0x1111111111111111,5,[2,5,3,4],false),(0x33003300330033,5,[2,4,5,0],false),(0xf0000000f00,4,[1,0,5],false),(0xf000f000f000f,6,[1,5,0,4],false),(0x55005500550055,5,[1,2,4,5],false),(0xf0f0f0f000000000,4,[4,3,0,1],true),(0xf0f00000000,3,[3,0,1],true),(983055,3,[1,4,0],false),(0xf000f000f000f0,4,[4,0,5,1],true),(0x303030303030303,5,[5,3,4,0],false),(0xcccccccc,4,[3,4,0,2],true),(0x555500005555,5,[2,5,1,3],false),(0x11111111,3,[2,4,3],false),(0xf0f0f0f0,5,[3,0,4,1],true),(21845,4,[1,2,3],false),(0x505050505050505,8,[1,5,3,4],false)]
set_option maxHeartbeats 0 in
theorem stop_y0 : SliceProp true stop_R stop_T (0x5555555555555555,9,[2,1,5,3,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y1 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,9,[1,0,5,3,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y2 : SliceProp true stop_R stop_T (0xffffffff,8,[1,2,0,3,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y3 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,7,[3,4,0,5,1],true) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y4 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,7,[1,2,5,0,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y5 : SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[3,4,5,0,2],true) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y6 : SliceProp true stop_R stop_T (0xff000000ff00,5,[1,2,5,0],false) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y7 : SliceProp true stop_R stop_T (0x3333333333333333,6,[2,5,3,4,0],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y8 : SliceProp true stop_R stop_T (0x11001100110011,4,[2,4,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y9 : SliceProp true stop_R stop_T (65280,4,[1,0,2],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y10 : SliceProp true stop_R stop_T (0x1111111111111111,5,[2,5,3,4],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y11 : SliceProp true stop_R stop_T (0x33003300330033,5,[2,4,5,0],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y12 : SliceProp true stop_R stop_T (0xf0000000f00,4,[1,0,5],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y13 : SliceProp true stop_R stop_T (0xf000f000f000f,6,[1,5,0,4],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y14 : SliceProp true stop_R stop_T (0x55005500550055,5,[1,2,4,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y15 : SliceProp true stop_R stop_T (0xf0f0f0f000000000,4,[4,3,0,1],true) := mkSlice (w := 36) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y16 : SliceProp true stop_R stop_T (0xf0f00000000,3,[3,0,1],true) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y17 : SliceProp true stop_R stop_T (983055,3,[1,4,0],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y18 : SliceProp true stop_R stop_T (0xf000f000f000f0,4,[4,0,5,1],true) := mkSlice (w := 4) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y19 : SliceProp true stop_R stop_T (0x303030303030303,5,[5,3,4,0],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y20 : SliceProp true stop_R stop_T (0xcccccccc,4,[3,4,0,2],true) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y21 : SliceProp true stop_R stop_T (0x555500005555,5,[2,5,1,3],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y22 : SliceProp true stop_R stop_T (0x11111111,3,[2,4,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y23 : SliceProp true stop_R stop_T (0xf0f0f0f0,5,[3,0,4,1],true) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y24 : SliceProp true stop_R stop_T (21845,4,[1,2,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y25 : SliceProp true stop_R stop_T (0x505050505050505,8,[1,5,3,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
theorem stop_Y : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_y0,stop_y1,stop_y2,stop_y3,stop_y4,stop_y5,stop_y6,stop_y7,stop_y8,stop_y9,stop_y10,stop_y11,stop_y12,stop_y13,stop_y14,stop_y15,stop_y16,stop_y17,stop_y18,stop_y19,stop_y20,stop_y21,stop_y22,stop_y23,stop_y24,stop_y25,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(12,[]),(16,[]),(22,[]),(11,[]),(19,[]),(17,[]),(5,[]),(20,[]),(21,[]),(15,[]),(24,[]),(10,[]),(8,[]),(3,[]),(4,[]),(9,[(1,0,1)]),(6,[]),(18,[]),(7,[]),(13,[]),(1,[]),(11,[(1,0,2)]),(14,[]),(4,[(1,0,4)]),(2,[]),(6,[(1,0,3)]),(6,[(1,0,3),(1,1,2)]),(11,[(1,0,1)]),(23,[]),(4,[(1,0,4),(1,1,2)]),(10,[(1,0,3)]),(1,[(1,0,4),(0,3,5)]),(4,[(1,1,4)]),(4,[(1,0,4),(1,1,4)]),(5,[(1,1,4)]),(12,[(1,0,1)]),(3,[(1,1,4)]),(3,[(3,1,4)]),(1,[(1,0,4),(0,0,3)]),(2,[(1,0,4)]),(2,[(2,0,4)]),(2,[(1,0,4),(0,5,3)]),(0,[(2,1,4)]),(4,[(1,1,2)]),(3,[(3,1,4),(1,2,5)]),(5,[(1,2,4)]),(0,[(0,1,3),(1,1,4)]),(8,[(1,0,2)]),(0,[]),(4,[(1,1,2),(3,2,4)]),(3,[(2,1,3)]),(1,[(1,0,4),(3,0,2),(1,6,4)]),(1,[(2,0,4),(0,0,3)]),(0,[(1,1,4),(1,0,2),(3,2,5)]),(5,[(1,0,3)]),(1,[(0,0,3),(1,5,1)]),(5,[(2,1,3)]),(0,[(1,1,4),(2,5,3)]),(3,[(1,1,4),(3,1,4)]),(0,[(2,1,4),(1,0,2)]),(1,[(1,0,4),(0,3,5),(1,1,6)]),(0,[(1,1,4),(2,1,4)]),(1,[(0,0,3),(1,0,2)]),(2,[(2,0,4),(1,2,5)]),(1,[(1,0,4)]),(3,[(1,1,4),(0,0,5)]),(4,[(1,2,4)]),(0,[(2,1,4),(1,0,4)]),(2,[(1,1,4)]),(3,[(1,0,3)]),(1,[(1,0,4),(0,3,5),(2,0,4)]),(1,[(1,0,4),(2,2,4)]),(1,[(3,0,2),(1,5,4),(3,1,6)]),(1,[(2,0,4),(1,1,5),(1,4,6),(1,2,6)]),(4,[(3,2,4)]),(1,[(1,0,4),(2,2,5)]),(1,[(3,0,3),(1,5,4)]),(0,[(3,3,4),(1,5,1)]),(2,[(1,0,4),(0,3,5),(1,2,6)]),(4,[(2,0,4),(1,1,2)]),(0,[(2,1,4),(1,0,2),(2,6,4),(3,2,4)]),(7,[(1,0,3)]),(1,[(3,0,2),(3,2,4)]),(4,[(2,0,4)]),(1,[(3,2,4),(1,5,0)]),(0,[(1,1,4),(1,0,2),(0,3,5)]),(4,[(3,2,4),(1,5,0)]),(2,[(0,0,3)]),(2,[(3,0,3)]),(0,[(0,1,3),(1,1,4),(3,3,6)]),(2,[(1,0,4),(2,0,4)]),(1,[(0,0,3),(1,5,1),(1,0,4)]),(0,[(3,3,4),(3,5,1)]),(1,[(1,0,4),(0,2,5)]),(0,[(1,1,4),(3,3,5),(1,0,6)]),(1,[(3,2,4),(1,5,0),(0,3,6)]),(0,[(0,1,3),(1,5,4),(1,0,2),(3,2,4)]),(10,[(3,2,3)]),(0,[(1,1,4),(2,1,4),(1,0,2),(2,7,4)]),(0,[(1,1,4),(1,0,2),(2,1,4),(3,2,4)]),(3,[(0,0,4),(1,5,2)]),(0,[(1,1,4)]),(8,[(1,0,1)]),(0,[(1,1,4),(0,3,5),(2,1,3)]),(0,[(1,1,4),(1,0,2),(0,1,3),(1,7,2)]),(0,[(2,1,4),(1,0,2),(3,2,4),(1,5,7)]),(14,[(1,0,2)]),(3,[(3,0,4)]),(0,[(1,1,4),(3,3,5),(2,1,4)]),(0,[(1,1,4),(1,0,2),(2,1,4)]),(0,[(1,1,4),(2,1,4),(1,0,4),(2,7,2)]),(0,[(1,0,2),(2,5,4),(0,1,3)]),(0,[(3,2,4),(1,5,1)]),(3,[(3,0,4),(1,0,3)]),(0,[(1,1,4),(2,1,4),(1,2,4),(1,7,0)]),(1,[(3,0,2),(3,2,4),(1,6,0)]),(0,[(1,0,2),(1,1,4),(0,6,3),(3,2,6)]),(1,[(3,3,4),(1,5,0)]),(0,[(1,1,4),(1,0,4),(0,3,5)]),(3,[(1,1,4),(3,0,5)]),(0,[(1,1,4),(1,0,4),(2,1,4)]),(0,[(1,1,2),(2,1,4)]),(0,[(3,2,4),(1,5,1),(0,3,6)]),(1,[(3,2,4),(1,5,0),(0,0,2)]),(1,[(0,0,2),(3,2,4)]),(0,[(2,1,4),(1,0,2),(3,5,6)]),(1,[(1,0,4),(1,2,4)]),(0,[(1,1,4),(1,0,2),(0,1,3)]),(0,[(1,1,4),(0,3,5)]),(4,[(1,1,4),(2,5,2)]),(0,[(1,1,2)]),(6,[(1,1,2),(2,4,3)]),(1,[(3,3,4)]),(3,[(0,0,4),(1,5,1)]),(0,[(1,0,2),(2,5,4)]),(0,[(1,3,4)]),(0,[(2,1,4),(1,2,5),(1,0,4)]),(0,[(2,1,4),(1,2,5)]),(1,[(1,0,4),(3,2,3)]),(2,[(2,1,4)]),(0,[(3,2,4),(3,5,1)]),(0,[(3,1,4)]),(0,[(0,1,4)]),(0,[(1,1,4),(2,1,4),(3,2,5)]),(1,[(1,0,4),(3,3,5)]),(0,[(1,1,4),(2,1,4),(1,6,2)]),(1,[(1,0,4),(1,2,5)]),(0,[(1,1,4),(3,2,5)]),(1,[(1,0,4),(3,2,5)]),(0,[(1,1,4),(1,0,2),(3,1,6)]),(1,[(2,0,4),(1,1,5),(1,4,6)]),(0,[(1,1,4),(1,0,2),(2,1,4),(3,2,5)]),(0,[(2,1,4),(1,2,5),(1,0,2)]),(0,[(2,1,4),(1,0,2),(2,6,4)]),(0,[(1,0,4),(3,2,4),(1,6,1),(0,3,7)]),(3,[(1,0,1)]),(0,[(1,1,4),(1,0,2),(2,1,4),(1,7,2)]),(0,[(2,1,4),(1,2,5),(1,2,4)]),(0,[(2,1,4),(1,2,5),(1,0,2),(2,7,4)]),(0,[(1,1,4),(0,3,5),(1,0,2),(2,7,4)]),(0,[(1,1,4),(1,0,4),(3,3,5)]),(0,[(1,1,4),(1,0,2),(2,6,4)]),(0,[(2,1,4),(1,2,5),(1,2,4),(1,7,0)]),(1,[(3,2,4),(1,5,0),(0,3,6),(1,1,7)]),(0,[(1,1,4),(1,0,4),(1,3,4),(0,3,5)]),(0,[(1,1,4),(1,0,2),(3,3,5)]),(0,[(1,1,4),(3,3,5),(1,0,6),(2,1,4)]),(1,[(3,2,4),(3,5,0)]),(9,[(3,1,2)]),(1,[(0,0,3),(3,3,4),(1,6,0)]),(0,[(2,1,3)]),(1,[(0,0,3),(1,5,1),(2,0,4)]),(0,[(1,1,4),(1,0,4),(0,1,3)]),(0,[(1,1,3)]),(4,[(2,0,4),(1,1,4)]),(0,[(0,1,3),(1,5,4),(1,2,4),(1,7,0)]),(0,[(0,1,3),(1,0,2),(1,2,3)]),(2,[(0,0,3),(1,5,2)]),(4,[(1,2,4),(1,5,1)]),(1,[(0,0,3),(1,5,4)]),(0,[(1,0,2),(0,1,3),(1,6,4)]),(0,[(0,1,3),(1,2,3)]),(0,[(3,1,4),(1,5,0)]),(0,[(1,1,2),(1,0,4)]),(1,[(0,0,3),(1,5,4),(2,0,4)]),(0,[(1,1,4),(1,0,2),(1,2,3),(0,5,7)]),(0,[(1,0,4),(2,5,2)]),(0,[(0,1,3),(1,5,4),(1,0,4)]),(2,[(3,0,1),(1,5,4),(3,2,6)]),(3,[(1,1,4),(1,0,1)]),(0,[(1,1,4),(1,0,2),(3,2,4)]),(1,[(1,0,4),(2,2,5),(2,3,6)]),(3,[(0,0,4)]),(0,[(1,1,4),(1,0,2),(2,6,4),(3,2,5)]),(0,[(1,1,4),(1,0,2),(0,5,6)]),(0,[(1,1,4),(1,0,2),(3,5,6)]),(0,[(1,0,4),(0,5,3),(1,2,6)]),(3,[(1,0,4)]),(0,[(1,1,4),(1,2,4),(1,6,0),(3,2,5)]),(0,[(1,1,4),(1,0,4)]),(0,[(1,1,4),(1,0,4),(1,3,4)]),(0,[(0,1,3),(3,3,4)]),(0,[(1,0,4),(1,1,4),(0,6,3),(2,1,4)]),(0,[(1,1,4),(0,3,5),(1,2,4),(1,7,0)]),(0,[(1,1,4),(1,0,4),(3,3,5),(2,1,4)]),(0,[(0,1,3),(3,3,4),(1,6,1)]),(0,[(1,1,4),(1,0,4),(1,2,5)]),(0,[(1,1,4),(1,0,4),(3,2,5)]),(13,[(3,1,3)]),(0,[(1,1,4),(1,2,4),(1,6,0)]),(0,[(1,1,4),(1,0,4),(2,6,2)]),(0,[(1,1,4),(1,0,2)]),(0,[(1,1,4),(1,0,2),(0,3,5),(1,2,7)]),(0,[(1,0,2),(1,1,4),(0,6,3),(2,1,4)]),(0,[(1,1,4),(0,3,5),(3,3,4)]),(0,[(1,1,4),(1,0,2),(0,3,5),(3,2,4)]),(0,[(1,1,4),(1,0,2),(3,3,5),(3,2,5)]),(0,[(1,1,4),(1,0,2),(1,2,3)]),(3,[(0,0,4),(1,5,1),(1,0,3)]),(2,[(0,0,1),(1,5,4)]),(2,[(1,0,4),(0,0,1)]),(2,[(3,0,1),(2,0,4)]),(2,[(3,0,1),(1,5,4)]),(5,[(2,0,4)]),(1,[(2,0,4),(1,1,5)]),(1,[(2,0,4),(1,2,4)]),(0,[(2,1,4),(1,2,4)]),(1,[(2,0,4),(1,1,5),(1,4,6),(3,3,7)]),(1,[(2,0,4),(2,2,4)]),(1,[(1,0,4),(1,0,2),(2,6,4)]),(0,[(2,1,4),(1,0,2),(3,2,4)]),(1,[(2,0,4),(1,1,5),(1,2,6)]),(0,[(2,1,4),(1,0,4),(2,6,2)]),(0,[(2,1,4),(1,2,4),(1,6,0)]),(0,[(0,1,3),(1,5,4),(1,0,4),(2,7,2)]),(0,[(2,1,4),(1,2,5),(1,0,2),(3,5,7)]),(1,[(2,0,4),(1,1,5),(2,2,4)]),(1,[(2,0,4)]),(1,[(2,0,4),(1,2,5)]),(0,[(0,1,3),(1,5,4),(1,0,2),(1,2,3)]),(0,[(1,1,4),(3,3,5),(3,2,5)]),(0,[(1,1,4),(1,0,2),(3,3,5),(2,1,4)]),(0,[(1,1,4),(0,3,5),(1,4,6)]),(0,[(1,1,4),(0,5,3),(3,3,5),(1,0,7)]),(0,[(1,1,4),(0,3,5),(1,2,6)]),(0,[(1,1,4),(0,3,5),(1,2,4)]),(0,[(1,1,4),(0,3,5),(3,2,4)]),(0,[(1,1,4),(0,3,5),(3,2,5)]),(1,[(1,0,4),(0,3,5),(3,2,5)]),(1,[(1,0,4),(3,3,5),(2,0,4),(1,1,7)]),(1,[(1,0,4),(3,3,5),(2,0,4)]),(0,[(1,1,4),(1,3,4)]),(1,[(1,0,4),(3,3,5),(3,2,5)]),(0,[(1,1,4),(1,2,3)]),(0,[(1,1,4),(1,2,3),(0,5,6)]),(1,[(1,0,4),(2,0,4)]),(1,[(1,0,4),(2,0,4),(3,2,5)]),(0,[(1,1,4),(1,2,4)]),(0,[(1,1,4),(1,2,4),(3,2,5)]),(0,[(1,1,4),(1,2,5)]),(0,[(1,1,4),(1,1,2),(2,6,4)]),(7,[(3,2,3)]),(1,[(3,3,4),(3,5,0)]),(0,[(2,1,3),(1,0,2),(3,5,6)]),(1,[(3,0,3),(1,5,4),(1,0,4)]),(1,[(1,2,3)]),(1,[(3,2,4)]),(0,[(1,2,3),(2,5,1)]),(0,[(1,2,3),(1,0,2),(2,6,4),(2,5,7)]),(1,[(0,0,4)]),(0,[(3,1,3),(1,5,4),(1,1,4)]),(0,[(1,3,4),(2,5,1)]),(25,[(2,1,3),(0,0,4)]),(0,[(0,1,4),(1,1,4),(3,5,6)]),(0,[(1,0,2),(2,5,4),(1,1,6)]),(2,[(0,0,3),(1,5,2),(1,0,4)]),(0,[(0,1,3)]),(3,[(2,1,3),(1,5,0)]),(1,[(3,0,4)]),(0,[(1,0,2),(3,2,4),(1,6,1),(0,3,7)]),(1,[(0,0,3),(1,5,1),(1,0,4),(2,7,3)]),(1,[(2,2,4)]),(0,[(1,3,4),(1,5,1)]),(1,[(1,0,2)]),(0,[(1,1,2),(1,3,4)]),(0,[(3,1,4),(1,5,0),(3,2,6)]),(0,[(0,1,3),(1,5,4),(1,2,4),(1,7,0),(1,2,3)]),(0,[(1,1,2),(2,5,3)]),(0,[(2,3,4)]),(1,[(1,0,2),(0,3,5)]),(1,[(1,3,4),(2,5,2)]),(0,[(3,3,4),(1,5,0),(1,1,2)]),(0,[(1,0,4),(1,1,2),(2,6,4)]),(0,[(1,3,4),(1,5,2)]),(0,[(1,3,4),(2,5,2)]),(0,[(1,1,2),(3,3,4)]),(0,[(1,3,4),(2,5,2),(1,1,2)]),(1,[(1,3,4),(1,0,2)]),(1,[(2,0,2),(1,5,4)]),(0,[(1,0,4),(0,1,5),(1,2,6)]),(0,[(1,0,4),(0,1,5)]),(0,[(1,0,2),(2,5,4),(2,3,6)]),(0,[(1,0,4)]),(1,[(1,3,4),(2,0,2)]),(0,[(0,3,4)]),(0,[(1,0,4),(2,1,2)]),(1,[(2,0,2)]),(0,[(1,1,2),(2,5,4)]),(0,[(1,0,4),(2,1,2),(1,6,4)]),(0,[(2,1,2),(1,5,4)]),(0,[(2,1,2)]),(1,[(1,3,4)]),(1,[(1,0,2),(2,5,4)]),(1,[(1,3,4),(2,5,0)]),(0,[(1,3,4),(1,2,3)]),(0,[(1,3,4),(3,2,3)]),(0,[(1,2,4)]),(0,[(2,1,4),(1,3,4)]),(0,[(1,2,3),(1,2,4)]),(0,[(1,2,3),(2,5,4)]),(1,[(2,0,4),(1,0,4),(3,6,2)]),(1,[(2,0,4),(1,0,4),(3,6,2),(2,3,7)]),(0,[(3,2,3)]),(0,[(2,1,4),(3,2,4),(1,0,2),(2,7,4),(1,6,8)]),(0,[(3,2,3),(1,5,4)]),(0,[(2,1,4),(3,2,4),(1,5,6),(1,0,2),(2,8,4)]),(0,[(2,1,4),(1,0,2),(3,2,4),(1,5,7),(0,3,8)]),(1,[(1,2,3),(2,5,0)]),(0,[(2,1,4),(1,0,2),(1,2,3)]),(2,[(2,0,4),(2,1,5)]),(1,[(1,2,4)]),(1,[(1,2,4),(2,5,1)]),(1,[(1,2,4),(2,5,0)]),(0,[(1,2,4),(1,0,5),(0,3,6)]),(0,[(3,2,4)]),(0,[(3,2,4),(1,5,1),(1,0,5),(0,3,6)]),(0,[(3,2,4),(1,5,0)]),(0,[(3,2,4),(1,5,3)]),(0,[(2,1,4),(1,5,2),(1,0,2),(3,1,7)]),(0,[(2,3,4),(1,5,2)]),(0,[(2,3,4),(1,2,3)]),(0,[(1,0,2),(3,1,4)]),(0,[(3,1,4),(1,5,2)]),(0,[(3,1,4),(1,5,3)]),(2,[(1,1,4),(3,0,5)]),(0,[(2,1,4),(1,0,2),(3,1,6)]),(0,[(3,3,4)]),(1,[(2,0,4),(1,0,2)]),(0,[(2,1,4),(1,1,2),(1,0,4)]),(0,[(3,1,4),(1,0,2),(3,5,6)]),(0,[(2,1,4),(1,0,2),(1,1,6)]),(0,[(2,1,4),(1,0,4),(3,1,2)]),(0,[(0,1,3),(1,4,5),(2,1,4)]),(0,[(2,1,4),(3,1,2)]),(0,[(2,1,4),(1,0,2),(3,1,4)]),(0,[(3,3,4),(1,5,0)]),(0,[(2,1,4),(3,2,4),(1,5,6),(0,3,7)]),(0,[(1,2,3)]),(0,[(1,2,3),(2,5,1),(1,4,6)]),(0,[(2,1,4),(1,2,3)]),(0,[(1,0,2),(3,1,5),(1,4,6)]),(0,[(1,0,2),(1,2,3),(0,3,5),(1,4,7)]),(0,[(1,0,2),(0,3,5),(1,2,3),(0,7,4)]),(0,[(1,0,2),(1,2,3),(3,3,5)]),(0,[(1,2,3),(1,0,2),(2,6,4)]),(0,[(1,0,2),(3,1,5),(1,4,6),(3,2,7)]),(0,[(1,0,2),(2,5,1),(1,4,6),(3,4,5)]),(0,[(1,0,2),(0,3,5)]),(2,[(0,1,3)]),(0,[(1,0,2),(0,3,5),(1,4,6)]),(0,[(1,0,2),(0,5,3),(1,4,6),(3,4,5)]),(1,[(0,0,3),(1,5,1),(1,2,6)]),(0,[(1,0,2),(0,3,5),(3,2,4)]),(0,[(1,0,2),(3,1,5)]),(0,[(1,0,2),(0,5,1),(3,4,5)]),(0,[(0,1,3),(1,5,4)]),(1,[(0,0,2),(3,2,4),(1,5,6)]),(0,[(1,0,2),(0,1,5),(3,2,4)]),(2,[(0,0,1)]),(0,[(1,0,2),(0,3,5),(3,2,4),(1,6,7)]),(0,[(1,1,4),(1,0,2),(0,1,6)]),(0,[(1,0,2),(0,5,1),(1,4,6),(3,4,5)]),(0,[(1,0,2),(2,5,4),(3,1,5)]),(0,[(1,0,2),(2,3,4),(1,6,2)]),(0,[(1,0,2),(1,3,4),(0,5,6)]),(0,[(1,0,2),(1,3,4),(2,6,2)]),(0,[(1,0,2),(1,3,4),(1,2,3)]),(0,[(1,0,2),(2,3,4),(1,2,3)]),(0,[(1,0,2),(0,3,5),(3,2,4),(2,7,3)]),(1,[(0,0,3),(1,5,1),(1,4,6)]),(0,[(1,0,2),(1,3,4),(2,6,1)]),(0,[(1,0,2),(1,3,4)]),(1,[(3,3,4),(3,5,2)]),(0,[(1,0,2),(0,5,3),(3,4,5)]),(1,[(0,0,3),(1,5,1),(2,4,6)]),(0,[(1,0,2),(0,3,5),(3,3,4)]),(0,[(1,0,2),(3,1,5),(3,2,4)]),(0,[(1,0,2),(1,2,3)]),(1,[(3,0,2),(3,2,4),(1,5,6),(3,1,7)]),(1,[(3,0,2),(3,2,4),(1,5,6)]),(0,[(1,0,2),(1,2,3),(3,1,5)]),(0,[(1,0,2),(1,2,3),(3,1,6)]),(0,[(1,0,2),(1,2,3),(0,3,5)]),(2,[(3,0,1)]),(1,[(0,3,4)]),(0,[(1,0,2),(3,2,4),(1,6,3)]),(0,[(1,0,4),(3,3,5),(1,1,6)]),(1,[(3,2,4),(2,2,4)]),(0,[(1,0,4),(3,3,5)]),(0,[(1,0,2),(3,2,4),(3,4,5)]),(0,[(0,1,3),(1,5,4),(1,0,4),(3,3,7)]),(1,[(2,2,4),(1,5,0)]),(2,[(2,1,4),(1,0,5)]),(0,[(1,0,2),(2,5,4),(3,1,6)]),(0,[(1,0,4),(0,3,5)]),(0,[(1,0,4),(1,2,3)]),(0,[(1,0,4),(1,3,4),(2,6,1)]),(0,[(1,0,2),(2,5,4),(3,1,6),(2,3,7)]),(0,[(1,0,2),(2,5,4),(2,1,6)]),(0,[(1,0,4),(1,3,4)]),(2,[(2,1,4),(2,0,5)]),(0,[(0,1,3),(1,5,4),(1,0,4),(1,2,3)]),(0,[(1,0,2),(2,3,4)]),(0,[(1,0,4),(3,1,5),(1,2,6)]),(0,[(1,0,4),(3,1,5)]),(2,[(1,1,4),(0,0,5)]),(1,[(3,2,4),(1,5,0),(3,0,2),(3,7,3)]),(0,[(1,1,4),(0,1,3),(1,6,4)]),(0,[(1,0,2),(3,3,5)]),(0,[(1,0,2),(0,1,5),(1,4,6)]),(0,[(1,0,2),(0,1,5)]),(0,[(1,0,2)]),(0,[(1,0,2),(3,3,5),(1,1,6)]),(0,[(1,0,2),(3,2,4)]),(1,[(0,0,3),(1,5,1),(1,0,2)]),(0,[(1,2,4),(1,5,0)]),(1,[(0,0,3),(1,5,1),(3,0,4)]),(0,[(1,0,2),(2,5,4),(0,3,6)]),(0,[(1,2,4),(1,5,0),(3,2,4)]),(1,[(0,2,4)]),(0,[(0,1,3),(1,5,4),(1,0,4),(3,3,4)]),(0,[(1,2,4),(1,0,4),(2,6,2)]),(0,[(1,0,4),(1,2,4)]),(0,[(1,0,4),(3,2,3)]),(0,[(1,2,3),(1,2,4),(1,6,0)]),(0,[(1,0,4),(1,2,3),(2,6,1)]),(1,[(0,0,2),(1,5,1),(3,2,4),(1,7,0)]),(0,[(3,1,3),(1,0,2),(3,2,4)]),(0,[(1,1,4),(0,3,5),(0,1,4)]),(0,[(1,1,4),(0,1,4)]),(0,[(3,2,4),(1,5,0),(0,1,3)]),(0,[(0,1,4),(1,5,2)]),(0,[(0,1,4),(1,5,0),(1,1,4)]),(0,[(0,1,4),(1,5,0)]),(0,[(1,1,4),(1,1,3)]),(0,[(3,2,4),(1,5,0),(3,1,3)]),(0,[(3,1,3),(3,2,4)]),(0,[(3,1,3),(3,2,4),(1,5,6)]),(0,[(1,2,4),(3,1,3)]),(0,[(1,0,2),(2,5,4),(3,1,3)]),(0,[(3,2,4),(1,5,1),(0,1,3)]),(0,[(3,1,3),(1,0,2),(3,2,4),(1,5,7)]),(0,[(3,1,3),(1,0,2),(3,5,6)]),(0,[(1,0,2),(3,1,3)]),(1,[(3,0,3)]),(0,[(1,0,4),(2,5,2),(3,1,3)]),(0,[(1,2,4),(1,5,0),(3,1,3)]),(0,[(1,0,4),(3,1,3)]),(0,[(2,1,4),(1,0,2),(3,1,3)]),(0,[(2,1,4),(1,0,4),(3,1,3)]),(0,[(1,1,3),(2,1,4)]),(1,[(2,0,4),(3,0,3)]),(0,[(2,1,4),(3,1,3)]),(0,[(0,1,3),(3,2,4),(2,6,3)]),(0,[(0,1,3),(1,0,2),(1,2,3),(0,7,4)]),(0,[(1,1,4),(1,0,2),(0,3,5),(2,2,7)]),(0,[(0,1,3),(1,0,2),(3,2,4)]),(0,[(0,1,3),(1,0,2),(3,2,4),(1,5,7)]),(0,[(0,1,3),(3,3,4),(1,5,6)]),(0,[(0,1,3),(3,3,4),(1,6,0)]),(0,[(1,1,4),(1,0,4),(2,3,5)]),(0,[(1,1,4),(0,3,5),(1,0,4),(2,7,2)]),(0,[(1,1,4),(0,3,5),(2,1,4),(2,0,4)]),(1,[(0,0,3),(3,3,4)]),(0,[(1,1,4),(1,0,4),(0,3,5),(1,4,7)]),(0,[(0,1,3),(3,3,4),(1,6,2)]),(0,[(1,1,4),(1,0,2),(3,1,3)]),(0,[(1,1,4),(1,0,4),(3,3,4)]),(0,[(1,1,4),(1,0,4),(3,3,4),(2,5,7)]),(1,[(0,0,3),(1,2,3)]),(0,[(0,1,3),(1,2,4),(1,2,3)]),(0,[(0,1,3),(1,2,3),(0,6,4)]),(0,[(0,1,4),(1,0,2),(3,5,6)]),(0,[(1,0,2),(0,1,4)]),(0,[(1,0,4),(0,1,4)]),(0,[(1,2,4),(0,1,3)]),(0,[(0,1,3),(1,2,4),(2,6,3)]),(0,[(0,1,3),(3,2,4)]),(0,[(0,1,3),(3,2,4),(1,5,6)]),(0,[(1,1,4),(2,1,3)]),(0,[(2,1,3),(1,2,3)]),(0,[(2,1,3),(3,3,4)]),(0,[(2,1,3),(0,3,4)]),(0,[(2,1,3),(1,0,2),(1,2,3)]),(1,[(1,0,3)]),(0,[(2,1,3),(1,0,2),(3,5,6),(1,2,3)]),(0,[(1,1,3),(1,0,2)]),(0,[(1,0,2),(2,1,3)]),(0,[(1,0,4),(2,1,3)]),(0,[(1,1,3),(1,0,2),(0,5,6)]),(0,[(1,1,3),(0,5,4)]),(0,[(2,1,3),(1,1,4),(3,5,6)]),(0,[(2,1,3),(3,2,3)]),(1,[(2,0,3),(3,0,3),(1,6,2)]),(0,[(2,1,3),(1,5,2)]),(0,[(2,1,3),(3,5,4)]),(0,[(2,1,3),(1,5,4)]),(1,[(2,0,3)]),(0,[(2,1,3),(1,5,0),(3,4,6),(1,2,7)]),(0,[(2,1,3),(1,5,0),(1,1,4),(0,7,3)]),(0,[(2,1,3),(1,5,0),(1,1,4)]),(0,[(2,1,3),(1,5,0)]),(0,[(1,1,3),(2,5,2)]),(0,[(1,2,3),(1,5,1)]),(0,[(1,1,3),(2,5,4)]),(0,[(3,1,3),(1,5,2)]),(0,[(1,1,4),(1,0,4),(3,1,3)]),(1,[(1,0,4),(3,0,3)]),(0,[(1,1,4),(3,1,3)]),(0,[(1,2,4),(3,1,3),(1,6,2)]),(0,[(3,1,3),(1,5,2),(1,0,2)]),(1,[(3,0,3),(1,5,2)]),(0,[(1,2,4),(1,5,0),(3,1,3),(1,7,2)]),(0,[(1,0,4),(3,1,3),(1,6,2)]),(0,[(3,1,3),(1,5,2),(2,1,4),(1,0,2)]),(0,[(3,1,3),(1,5,2),(2,1,4)]),(0,[(1,1,4),(1,0,2),(3,1,3),(1,7,2)]),(0,[(1,1,4),(3,1,3),(1,6,2)]),(2,[(1,0,4),(0,3,5),(2,0,4)]),(0,[(3,1,3),(3,5,4)]),(0,[(3,1,3),(1,5,4),(3,2,6)]),(0,[(3,1,3),(1,5,4),(1,2,6)]),(0,[(3,1,3),(1,5,4),(1,0,2),(3,2,6)]),(0,[(3,1,3),(1,5,4),(1,0,2),(2,7,4)]),(0,[(3,1,3),(1,5,4),(1,0,2)]),(0,[(1,1,3),(1,0,4)]),(0,[(3,1,3),(1,5,4),(1,0,4)]),(0,[(3,1,3),(1,5,4),(2,1,4)]),(0,[(3,1,3),(1,5,4),(1,1,4),(1,0,2)]),(0,[(3,1,3),(1,5,4)]),(0,[(3,1,3)]),(0,[(1,1,4),(1,2,5),(0,3,6)]),(0,[(3,3,4),(2,5,1)]),(0,[(1,1,4),(3,3,5),(2,1,2)]),(1,[(1,0,4),(2,0,2),(0,3,5)]),(1,[(1,0,4),(2,0,2)]),(0,[(1,1,4),(1,0,4),(2,1,2)]),(0,[(1,1,4),(2,1,2)]),(0,[(1,1,4),(1,0,4),(1,1,2)]),(1,[(1,0,4),(1,0,2)]),(0,[(1,1,4),(1,1,2)]),(0,[(1,1,4),(0,1,3),(1,6,2)]),(0,[(1,0,4),(0,1,3),(1,6,2)]),(1,[(1,0,4),(1,2,5),(0,3,6)]),(0,[(1,0,2),(0,5,1),(1,1,4),(2,7,2)]),(0,[(1,2,4),(1,5,0),(0,1,3),(1,7,2)]),(1,[(0,0,3),(1,5,2)]),(0,[(2,1,4),(1,2,4),(1,6,1)]),(0,[(1,1,4),(2,1,4),(1,2,4)]),(0,[(0,1,3),(1,5,2),(1,0,2)]),(1,[(1,0,4),(2,0,4),(1,6,1)]),(0,[(1,2,4),(0,1,3),(1,6,2)]),(1,[(0,0,3)]),(1,[(0,0,3),(1,0,3),(3,5,6)]),(0,[(1,1,4),(3,2,3)]),(1,[(0,0,3),(1,0,3)]),(0,[(0,1,3),(1,1,4),(1,0,2),(1,2,3)]),(0,[(2,1,4),(2,2,5)]),(0,[(0,1,3),(1,5,4),(3,3,4)]),(1,[(2,0,4),(2,3,5)]),(0,[(0,1,3),(1,5,4),(1,2,3)]),(0,[(0,1,3),(1,5,4),(1,2,4),(1,2,3)]),(0,[(0,1,3),(1,5,4),(1,2,4)]),(0,[(2,1,4),(1,0,2),(1,5,6)]),(0,[(0,1,3),(1,5,4),(3,2,4),(1,7,0)]),(0,[(2,1,4),(1,2,4),(2,2,5)]),(0,[(2,1,4),(1,0,2),(2,6,4),(2,2,5)]),(0,[(2,1,4),(1,0,2),(2,2,5)]),(0,[(2,1,4),(1,2,4),(1,6,0),(2,2,5)]),(0,[(2,1,4),(1,0,4),(2,2,5)]),(0,[(0,1,3),(1,1,4),(3,3,4)]),(0,[(2,1,4),(3,1,2),(1,6,4)]),(4,[(3,2,4),(1,5,1)]),(0,[(1,1,4),(1,2,4),(2,1,4),(3,7,2)]),(0,[(1,1,4),(1,0,2),(2,1,4),(3,7,2)]),(0,[(1,1,4),(1,2,4),(1,6,0),(2,1,4),(3,8,2)]),(0,[(1,1,4),(1,0,4),(2,1,4),(3,7,2)]),(0,[(1,1,4),(2,1,4),(3,6,2)]),(0,[(0,1,3),(1,5,4),(3,2,4)]),(0,[(0,1,3),(1,5,4),(1,2,6)]),(0,[(0,1,3),(1,5,4),(3,2,6)]),(0,[(0,1,3),(3,5,4)]),(0,[(0,1,3),(1,5,2)]),(0,[(1,1,4),(1,0,2),(1,2,3),(0,7,4)]),(0,[(0,1,3),(1,0,4),(3,3,4)]),(1,[(0,0,3),(0,3,4)]),(0,[(0,1,3),(1,0,4),(3,3,6)]),(0,[(0,1,3),(1,0,4),(1,2,3)]),(0,[(0,1,3),(1,2,4),(1,6,0),(1,2,3)]),(3,[(0,0,4),(1,0,3)]),(0,[(1,1,4),(1,0,2),(0,3,6),(1,4,7)]),(0,[(1,1,4),(1,0,2),(0,3,6)]),(0,[(1,2,4),(1,5,0),(0,1,3)]),(0,[(1,0,4),(2,5,2),(0,1,3)]),(0,[(1,0,2),(0,1,3)]),(0,[(0,1,3),(1,0,2),(3,5,6)]),(1,[(1,0,4),(2,0,4),(2,2,4)]),(0,[(1,0,2),(1,2,3),(2,1,4),(1,1,4)]),(0,[(1,1,4),(1,2,3),(1,0,2),(0,7,3),(1,4,8)]),(0,[(1,1,4),(1,2,3),(1,0,2),(0,7,3)]),(0,[(0,1,3),(1,0,2),(3,5,6),(1,2,3)]),(0,[(0,1,3),(1,0,2),(3,3,4)]),(0,[(1,1,4),(1,0,2),(2,3,5),(1,2,7)]),(0,[(1,1,4),(1,0,2),(2,3,5)]),(0,[(1,1,4),(1,0,2),(0,3,5),(1,2,3)]),(0,[(0,1,3),(1,0,2),(3,3,4),(1,7,1)]),(1,[(1,0,4),(0,3,5),(2,2,4)]),(0,[(1,1,4),(1,0,2),(0,3,5),(3,2,4),(2,5,8)]),(0,[(0,1,3),(1,0,2),(3,2,4),(2,7,3)]),(0,[(1,1,4),(0,3,5),(2,2,6)]),(1,[(1,0,4),(2,3,5)]),(0,[(1,1,4),(2,3,5)]),(0,[(1,1,4),(1,3,5)]),(0,[(1,1,4),(0,3,5),(1,2,3)]),(0,[(1,1,4),(0,3,5),(3,2,4),(2,5,7)]),(0,[(1,1,4),(0,3,5),(3,2,4),(1,7,0)]),(1,[(1,0,4),(0,3,5),(2,0,4),(1,7,1)]),(1,[(1,0,4),(0,3,5),(1,2,6)]),(4,[(1,0,4),(1,1,5)]),(0,[(1,1,4),(0,3,5),(3,3,5)]),(1,[(1,0,4),(0,3,5),(1,4,6)]),(0,[(0,1,3),(1,1,4),(1,2,3)]),(0,[(0,1,3),(1,5,4),(1,0,2),(3,2,6)]),(1,[(1,0,4),(0,3,5),(1,1,6),(1,4,6)]),(0,[(1,1,4),(2,3,4)]),(0,[(1,3,4),(2,1,4),(1,1,4)]),(0,[(1,1,4),(1,3,4),(0,3,5)]),(0,[(1,1,4),(1,0,2),(3,5,6),(1,4,7)]),(0,[(1,1,4),(1,0,2),(3,5,6),(2,3,7)]),(2,[(1,0,4),(0,1,5)]),(0,[(1,1,4),(1,0,2),(3,2,5),(0,5,6)]),(0,[(1,0,4),(0,1,3)]),(0,[(1,1,4),(1,0,2),(3,2,4),(2,5,7)]),(0,[(2,1,4),(1,0,2),(2,6,4),(1,1,4),(2,8,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,4,6,7,10,11,12,16,18,20,22,32,34,35,36,38,39,40,44],[0,1,5,8,9,13,14,15,17,19,21,23,24,25,26,27,28,29,30,31,33,37,41,42,43,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Y (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,16,64,128,1024,2048,4096,65536,262144,1048576,4194304,0x100000000,0x400000000,0x800000000,0x1000000000,0x4000000000,0x8000000000,0x10000000000,0x100000000000]
def stop_QM : List Nat := [1,2,32,256,512,8192,16384,32768,131072,524288,2097152,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x200000000,0x2000000000,0x20000000000,0x40000000000,0x80000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 655 655 0xfffffffffff 20 44 0x100000000000 0x100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff stop_PM stop_QM (toC16 stop_t.cuts) (toC16 (stop_t.kws.map mkKwM)) := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffffffff00000000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfffffffff0f0f0f0,0xffffccccffffcccc,0xcccc0000cccc,0xfffff0f0fffff0f0,0xffff0000f0f0,0xaaaaeeeeaaaaeeee,0xff00cc00ff00cc00,0xffff0000,0xffffffffff00ff00,0xffffcccc],[0xffffcc00ffffcc00,0xcc00cc00cc00cc00,0xffffffffffff0000,0xccccccccffffcccc,0xffaaeeaaffaaeeaa,0xfffffffffffff0f0,0x3333333330303030,0xffffffff0000cccc,0xff00cc00ff00cc,0xff000000ff0000,0xeeaaeeaaeeaaeeaa,0xffffffffcccccccc,0xccccccccc0c0c0c0,0xcccccccc0000cccc,0xffffff00ffffff00,0xf0f0f0f0fffff0f0],[0xff00ff00f000f000,0xffffeeeeffffeeee,0xfffff0f0,0xffff3333ffff3030,0xcc00cc00ff00cc00,0xffffffffaaaaeeee,0xeeeeeeeeaaaaeeee,0xccffccccccffcccc,0xcc00cc00cc00cc,0xcc00cccccc00cccc,0x333300003030,0xffffccccffffc0c0,0xffffcccc0000cccc,0xcccccccc,0xf0fff0f0f0fff0f0,0xffffccccf0f0c0c0],[0xccccffffcccc,0x5555111155551010,0xffffffffff00cc00,0xcc00cc0ccc0ccc,0xffffff00fffff000,0x3300330033003300,0xffff3333f0f03030,0xcccc0000c0c0,0xffffeeeeffaaeeaa,0x3333000033330000,0xffff3300ffff3300,0xffffccccff00cc00,0xcccc0000cccc0000,0xeeaaeeaaffaaeeaa,0xffffffffff000000,0xffffffffcc00cc00],[0xffffffff33003300,0xeeaaeeeeeeaaeeee,0xffffeeeeaaaaeeee,0xaaaaeeeeaaaaeaea,16711680,0xffffcc00,0x3333cccc3333cccc,0xff000000ff00,0xf3f3f0f0f3f3f0f0,0xf0fff0fcf0fff0fc,0xffffffffeeaaeeaa,0xff00cc0fff0ccc,0xfffffffff0f0,0xff00cc00ff00cf00,0xffccffccffccffcc,0xff000000ff000000],[0xffaaaaaaffaaaaaa,0xcccccc00cccccc,0x33ff33ff30f030f0,0xffffeeaaffffeeaa,0xff00ee00ff00ee,0xcccccc00cccccc00,0xffffffffffffcccc,0xffffeeee,0xff00ff00,0xffccccccffcccccc,52428,0xf0fcf0fcf0fcf0fc,0xfcfcf0f0fcfcf0f0,0xffff3300,0xffcccc00ffcccc,0xaaaaaaaaaaaaeeee],[0xffffcc00ff00cc00,0xffffeeaaffaaeeaa,0xffff0000cccc,0xffff0000ffffcccc,0xffff0000ff000000,0xcc000000cc00,0xcc00cc00ffffcc00,0xccccffffccccfcfc,0xffffaaaaffaaaaaa,0xffff00ccffff0ccc,0xffffff00,0x3333330033333300,0xfff0f0f0fff0f0f0,0xcccccccccc00cc00,0x3333333333003300,0x5555555555555050],[0xff00ff00ff00f000,0xffffffffffffcc00,0xeeeeeeeeeeaaeeaa,0xcc00ff00cc00,0xff33ff00f030f0,0xaaaaeeeeffffeeee,0x555555555050,0xff00ff00ffffff00,0xff003300ff003300,0xccffcccc,0xff00ff00ff00cc00,0xffffffffcc00cccc,0xff33ff33f030f030,0x3333333333333030,0xccccccccccccc0c0,0xccffccffc0f0c0f0],[0xffff3333ff003300,0x5555111150501010,0xff00cc00ff00c0,0xffff3030,0xff00cc00ffffcc00,0xffffffffffaaeeaa,0xccccccccffffc0c0,0xeeeeeeeeffffeeee,0x330000003300,0xff00f000ff00f0,0xff00ccccff00cccc,0xcccc0c0ccccc,0xcccc0000cccc0c0c,0xffffffffffff3300,0xffccffccfcccfccc,0xffffffffff00f000],[0x33cc33cc33cc33cc,0xffffccccfcfccccc,0xaaaaeeaaaaaaeeaa,0xff000000f000,0xffffc0c0,0x3333ffff3030,0xccccffffc0c0,0x111155551010,0x33ff000033ff0000,0xffff0000cccc0000,0xffff000033330000,0xffffffccffffffcc,0xffff00ccffff00cc,0xff00ff00cc00cc,0xffffffff0000ff00,0xffffffff00ff0000],[0xff00ff00f000f0,0xff00ffccff00ffcc,0xffcc0000ffcc,0xcc000000cc,0xffff0000f0f00000,0xff00ff00cc00cc00,0xff00ff00ff0000,0xffff0000cc00,0xff33cc00ff33cc00,0xffffffff0000cc00,0x3333ffff3030f0f0,0xff00ff00ff00cc,0xffffffff00cccccc,0xffffff00f0f0f0,0xcc00cc00cc0ccc0c,0xcc00cc00ff00cc],[0x33003300ffff3300,0xff00fffff000f0f0,0xaaaaaaeeaaaaaaee,0xccccffffc0c0f0f0,0xffffffff000000cc,0xffffffff00003300,0xffffff00f0f0f000,0xccffcc00ccffcc00,0xffffffffff003300,0xffffeeaa,0xcccccc00cfcfcf00,0x33ff333330ff3030,0xccccccccf0f0c0c0,0x33333333ffff3030,0xffff33fff0f030f0,0xffff0000ff000f00],[0xcccccccc0000c0c0,0xcccc00cccccc0ccc,0xff00ff00fffff000,0xeeaaeeaaffffeeaa,0x1155111110551010,0xeeee0000eeaa,0xffffaaaaffaaafaa,0xffff0000eeaa,0xffff0000ffaa0000,0xff00ee00ff00ee00,0x1111111155551010,0xffffff00ff00f000,0xffccffcc,0x3333303033333030,0xffff0000ff00,0xff330000ff330000],[0xff33ff00ff33ff00,0xccff0000ccff0000,0xffffffffcccc0000,0xffffffff00cc00cc,0xffff0000ffffff00,0x33000000330000,0x33330000,0xccccccccffccffcc,0xff00f000ff00f000,0xff00ff00ffccffcc,0xffff000000ff0000,0xcc000000cc0000,0xcccc0000,0xffffffffffccffcc,0xffffffffffffff00,0xcccccccc00cc00cc],[0xffffffff33330000,0xffcc0000ffcc0000,0xffccff00ffccff00,0x3333333333330000,0xccccc0c0ccccc0c0,13369548,0xcccccccccccc0000,0xccccffccccccffcc,0xcccc00cccccc00cc,0xccffccfcccffccfc,0xcccc0000cfcf0000,0xffffffffffcccccc,0xffff00003300,0xf0fc0000f0fc,0xffffff0033333300,0xffffccccffffcc00],[0xffffccccffcccccc,0xffff0000ffff00,0xffffffffcccccc00,0xffffffffccccc0c0,0xfffff0f0fcfcf0f0,0xff0000ccffcccc,0xccffccffccfcccfc,0xffccffccf0c0f0c0,0xffccfcccffccfccc,0xff000000ff000f00,0x333300003f3f0000,0xcc0ccc00cc0ccc,0x1155000011550000,0xffffffff33333030,0xffffff00cccccc00,0xffff3333ffff3300],[0xcccc00cccccc,0xfffff0f0f3f3f0f0,0xff33f030ff33f030,0xffffffff33333300,0xff00ffffcc00cccc,0xffffccccccffcccc,0xf0fff0fff0fcf0fc,0xcc00cc0ccc00cc0c,0xf0fcf0fc,0xffffff00cccccc,0xffffff00ffffcc00,0xfffffffffff0f0f0,0xcccccc00cccc,0xfcfcf0f0,0xf3f3f0f0,0xf0fff0f0],[0xccccccccccffcccc,0xcccccccccc00cccc,0xf0f0f0fcf0f0f0fc,0x55000000550000,0xccffccccc0f0c0c0,0xffffffff0c0ccccc,0xffaaeeeeffaaeeee,0x3333cccc,0xffcc0000ffcc00,0xffccff00f0c0f0,0x55004400550044,0xffffffff0000f0fc,0x3333333333003000,0x33333333f0f03030,0x33ff333330f03030,0x3333333300003030],[0xffccccccffcccfcc,0xffffffff3333cccc,0xffffccfff0f0c0f0,0xccccffccccccfccc,0xcccccc00ccc0cc,0xff00cc00ff00c000,0xffffffffffffeeaa,0xffffffffffffeeee,0xfcfccccc,0xff00aa00ff00aa,0xeeaaeeaeeeaaeeae,0xf1f5f0f0f1f5f0f0,0x333333003f3f3f00,0xccffccccc0ffc0c0,0xffaaaaaaffaaafaa,0xf0f5f0f4f0f5f0f4],[0xeeeeeeeeaaaaeaea,0xdddddddddddddcdc,0x8888cccc8888cccc,0xcc00cc00ff00cf00,0xf0f5f0f0f0f5f0f0,0xaaaaeeeea0a0e0e0,0xcccc3333cccc3c3c,0x55551010,0xf0fff0fef0fff0fe,0xffffccccff00cf00,0xffff5555ffff5050,0xffffeeeeffaaefaa,0xdddd0000dcdc,0xdddd5555dcdc]]
def stop_P3 : List (List Nat) := []
def stop_D3 : List (List Nat) := decS stop_W 10 [0x2198e4d46fb020d4,0x5908bab463b79b94,0x9aa02d14681d7984,0x6bbfb742194fd845,0x81d794440d130d84,201]
set_option maxHeartbeats 0 in
theorem stop_I3 : LevelN true stop_T 3 stop_D3 := levelStep_fast (nl := 0) (nx := []) (decH stop_P3 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_X3 := toC16 stop_D3
set_option maxHeartbeats 0 in
theorem stop_N3 : 10 = stop_D3.length := by decide +kernel
def stop_P4 : List (List Nat) := [[27,656,664,657,658,660,659,663,662,655,1,6,596,11,81,604],[661,132]]
def stop_D4x0 : List (List Nat) := decS stop_W 32 [0x6a4ca95602a918d5,0xab56ca8ab0d85379,0xd5c9ca8a2853028b,0x2419d2d5229198e0,0x7b852291986951fd,0x952ac19849522919,0xaa02d215309794ca,0xb70895c99b779153,0xb3d567f7db93956f,0xa567971d185670b9,0x307a4b7d53779b96,0x62fd70256fb707a5,0xbb71d956fb7008d5,0x7904502419e4d559,0xa59981d79545681d,0x901d920d53779b99,0x986955902d01d955,0x3956fb72c7d53911,433264]
set_option maxHeartbeats 0 in
theorem stop_I4x0 : LevelN true stop_T 4 stop_D4x0 := levelStep_fast (nl := 10) (nx := stop_X3) (decH stop_P4 12 [0x52261098650394]) stop_cfg stop_I3 stop_N3 rfl (by decide +kernel)
def stop_D4x1 : List (List Nat) := decS stop_W 32 [0x2ac7b52d3d4a1195,0x984952119d4d8560,0x4156702e4d540d11,0x60daa9ba5c97971d,0xb0b9395024ac30d5,0x1ab56bb28d71563,0x58562c0120d559aa,0x5c93779b95381d79,0x9c3b039563b79391,0x40d15597aa7a156,0x49530981d794563b,0x2930d19856794ca9,0x711b51197b8a2d52,0xd2d569c0394559bb,0x556f1d04ab5024eb,0x24198d2d533b79b9,0x8a219856328b3fd5,0x2c152c2d291985ca,27575]
set_option maxHeartbeats 0 in
theorem stop_I4x1 : LevelN true stop_T 4 stop_D4x1 := levelStep_fast (nl := 10) (nx := stop_X3) (decH stop_P4 20 [0x2193609294532719,0x80593294901]) stop_cfg stop_I3 stop_N3 rfl (by decide +kernel)
def stop_D4x2 : List (List Nat) := decS stop_W 11 [0x198c4d501d9abbc5,0x7a48b56fb728521,0xd1b5040d4130d559,0x42130d81b5590120,0x297ba2d52198d2d,0xa9d1d56779b94956,24652]
set_option maxHeartbeats 0 in
theorem stop_I4x2 : LevelN true stop_T 4 stop_D4x2 := levelStep_fast (nl := 10) (nx := stop_X3) (decH stop_P4 10 [0x3891797740691]) stop_cfg stop_I3 stop_N3 rfl (by decide +kernel)
def stop_D4 : List (List Nat) := (stop_D4x0 ++ (stop_D4x1 ++ stop_D4x2))
theorem stop_I4 : LevelN true stop_T 4 stop_D4 := (LevelN_append stop_I4x0 (LevelN_append stop_I4x1 stop_I4x2))
def stop_X4 := toC16 stop_D4
set_option maxHeartbeats 0 in
theorem stop_N4 : 75 = stop_D4.length := by decide +kernel
def stop_P5 : List (List Nat) := [[1,6,2,27,3,0,5,16,73,132,52,700,703,667,684,719],[659,721,725,677,664,687,692,728,668,686,48,657,716,663,722,683],[670,672,682,709,662,106,724,710,681,727,689,693,720,706,11,729],[671,26,702,697,695,701,690,656,713,665,74,660,707,717,81,658],[71,655,723,673,669,718,696,685,688,79,676,674,705,699,679,680],[61,192,711,714,726,9,45,80,654,326,708,704,712,666,100,4],[694,698,219,324,157,99,476,619,30,447,587,715,176,678,427,691],[117,661,597,34,18,111,164,399,205,242,152,175,628,595,589,115],[327,167,594,287,322,675]]
def stop_D5x0 : List (List Nat) := decS stop_W 32 [0xa7022963fb705896,0xa28b666b3b02166c,0x9660b9394696637a,0x42919849660b9246,0x391659041ab1962,0x11966ca8a285673b,0x9ba119496590487d,0x962a937d1194966a,0x73b2119630970392,0x29198637aa21eb66,0x19622919849538a2,0xb01f969632b4193d,0x2149667db2149666,0x9667aa21a3d667aa,0x27a48b66e90229d,0x4169662da4194963,0xca38a5b0d86c9039,0x1a46966229198496,0x696c979241cc6602,0x60393a1]
set_option maxHeartbeats 0 in
theorem stop_I5x0 : LevelN true stop_T 5 stop_D5x0 := levelStep_fast (nl := 75) (nx := stop_X4) (decH stop_P5 33 [0x41ab1d1a00a174f9,0x1cc1d19021342a1a,0xc195c4c3c4a2c73a,86661766]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x1 : List (List Nat) := decS stop_W 32 [0x1a407d630243a8b6,0x9610d021a4196602,0x6721eb496c972186,0x258e0d666b218496,0x9662b218b4d6ca8a,0x67391849662b2184,0x6b218696672c2186,0x1b2d6602a9147d66,0x6596701b2d69b670,0x2d0416602298e0d,0x916024130d1b6596,0x93779b956670b3d3,0x6a16370b9396ed69,0x6596701ab6377939,0x242919659604120d,0x3d6aa24119496ca0,0x3024b7d6aa24119a,0xb9396307a4127d66,0xc3d670b926c3d670,0x596bb715]
set_option maxHeartbeats 0 in
theorem stop_I5x1 : LevelN true stop_T 5 stop_D5x1 := levelStep_fast (nl := 75) (nx := stop_X4) (decH stop_P5 34 [0xc016a42c8c0897c6,0xc29a1048a297a999,0xf1de1d23bcd1daca,0xdc0ccaa24]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x2 : List (List Nat) := decS stop_W 32 [0xbb74163fb725c7d6,0x94a6d7d024195596,0x6602298696602daa,0x2297b8659707a1d9,0x2b416602ac849660,0x6027ed4a4965965a,0x72298659670190d6,0x7039566fb7025c93,0x242966fb7024639c,0x6610d7021a6c9e90,0xb7211b6602d3d4a1,0xf986302120d1b63b,0xb211984963700d29,0x194966242919496d,0x97971d41623a4a1,0x3916381d7905463,0x676b2119496c99b7,0x9db022963702ac19,0x97b6ca022919866e,393794]
set_option maxHeartbeats 0 in
theorem stop_I5x2 : LevelN true stop_T 5 stop_D5x2 := levelStep_fast (nl := 75) (nx := stop_X4) (decH stop_P5 51 [0xba30910914a924ec,0xb96fc4a3ca9aa939,0x20d10d300d3602d1,0xa0c93189f90aec89,0x30d40dd930dc9daa,0x33a12d64960d50d]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x3 : List (List Nat) := decS stop_W 32 [0x97791663028ed8b6,0x98630248beb69b30,0x4669c7025309729f,0x370b9399a669c702,0x7db216370b939196,0xeb496602297b56e9,0x563029ed8b621198,0x602daa946602daa9,0x9c4d662da4a19496,0x9624119869602411,0x41197b8623a11984,0x1496679a9ba14962,0x679218cc660a9aed,0x97218637793919a6,0x119667021c4d6c9e,0x7b9395e7d637040d,0xd4d8637b925e7d63,0x18660217beb66021,0x603918696c93739]
set_option maxHeartbeats 0 in
theorem stop_I5x3 : LevelN true stop_T 5 stop_D5x3 := levelStep_fast (nl := 75) (nx := stop_X4) (decH stop_P5 37 [0xa43430a832d4922d,0x5cb91b30b70dfa3e,0xa552d4b03b42d32b,0x5cafc1b0280d62df,366381]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x4 : List (List Nat) := decS stop_W 32 [0x39bed67039119696,0x37f7db93956370b9,0x9b3d56370b9396a6,0x9621d9198496370b,0xa94a1196021d9ab4,0x8a28602419d2d562,0x638a26a2986ca309,0x5a097b95621197b8,0x2298635a097b9463,0x638a22989a6c9e90,0x248b196602429e0d,0x8660a9d1dba163aa,0x37790b9637971d51,0x8d5637aa27a166,0x24a77d1194963fb7,0x1198695309779b95,0x97b85309779b9462,0x1b63024ced8b6211,0x660242969663b021,0x6db0217b]
set_option maxHeartbeats 0 in
theorem stop_I5x4 : LevelN true stop_T 5 stop_D5x4 := levelStep_fast (nl := 75) (nx := stop_X4) (decH stop_P5 58 [0xd5b090697a8abc59,0xdb0da0d209290d82,0xb2d7a2d02c0d7992,0xd7b40d06bd0dc2d,0xbc910d3919029e9e,0xf0dba5f0d25fa298,0x11d01d201d4a208b,2216064]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x5 : List (List Nat) := decS stop_W 32 [0xb041d966024ac496,0x96604ca9ba49659b,0x69c73b02662181b4,0x248b49632baa2416,0x869660248ba3d660,0x660b1d41ab667229,0x2418d4963aa021ab,0xb0d8667229849660,0x59bb411953098a29,0x9b0d86c9370b9396,0x668a2298496638a2,0x1d90aab65960248b,0x8e0d63024ded1630,0x60248beed668a229,0x3a1f969659679185,0x2919639c03954660,0x65960417d16e9024,0x248b1966bb72169,0x90b9659aa07a4163,199031]
set_option maxHeartbeats 0 in
theorem stop_I5x5 : LevelN true stop_T 5 stop_D5x5 := levelStep_fast (nl := 75) (nx := stop_X4) (decH stop_P5 52 [0x39b4bd2d6b14a901,0xd8cab6c41d31d184,0xd292121212f2d6e2,0x985a51d1c51d2a03,0xd0d8ea07b4813d36,0x23d1039ab5a]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x6 : List (List Nat) := decS stop_W 32 [0xb039156370b9b2d6,0x9198663b03941663,0x96302ac1986e9022,0xe9703916211981b4,0x7939166ca8a02866,0xd63722989a6c937,0x3941196963021d92,0xa9496c9ca0229860,0xc2411941d637954c,0x30deb66041abbc61,0x6040d41194960241,0x7939516670b93949,0x416c938a2298633b,0x70b9396963bb2e1d,0x72c026670b926966,0xa453779b954966fb,0x966d7d02456f1d07,0x71c2141d667021a6,0x91cc667793914966,26371]
set_option maxHeartbeats 0 in
theorem stop_I5x6 : LevelN true stop_T 5 stop_D5x6 := levelStep_fast (nl := 75) (nx := stop_X4) (decH stop_P5 63 [0xb963ea0cb9b33dbb,0x93a79343ddb0993b,0x61d7953d599a4952,0xc90d5b71d6954beb,0xcbfbe970dbb7adb9,0x9fb8a300d727963d,0x910912121231d1e,957623]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x7 : List (List Nat) := decS stop_W 32 [0x3916969b70391196,0x49663729f98666b0,0x3726a298667040d1,0x2181b6602c2d2986,0xd86c97039169632b,0x17b8a2d66ca0283,0x94962d3d41194966,0x5901d9ab52a93a11,0xa9ba6602e3dda4a6,0x65960190d86305da,0x1d04895604190dbc,0xd1a463739119866f,0x66739119496602a7,0x2b211986e9721198,0x120d624130d19863,0x965967aa21659670,0x32b193d863bb721d,0x9d4d6c9ca0242966,0x866e971f98602411,0x636b1f9]
set_option maxHeartbeats 0 in
theorem stop_I5x7 : LevelN true stop_T 5 stop_D5x7 := levelStep_fast (nl := 75) (nx := stop_X4) (decH stop_P5 47 [0xd0b064c3ca80d21d,0x41ab46a14c911d73,0x5957c0102b35b691,0xda040a0d99206253,0x1ba90193981d]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x8 : List (List Nat) := decS stop_W 32 [0x29b0d86372291986,0x2b2411949638afed,0x9ba162b24119b4d6,0x67971d04163796aa,0x72586997971d5416,0xd966bb28d04163fb,0x721198696302d021,0xa9ba166ca02483d6,0x659657d018630979,0x2e3dda4667022969,0xd296024ac1949660,0x97d241d966024c2,0xa8a2586672c08916,0xa9660a94aba1699c,0xda0d0246379054c,0x28b69b677901661,0xba6999b779516637,0x4ca9d1d6306a4ca9,0x1196c95979415305,0x6e970229637aa2]
set_option maxHeartbeats 0 in
theorem stop_I5x8 : LevelN true stop_T 5 stop_D5x8 := levelStep_fast (nl := 75) (nx := stop_X4) (decH stop_P5 47 [0x97b50d0eb83dba76,0x1dc8b89c0dd960dd,0x971d70c5596a41d0,0xc61d02b7993df9b,0xa3d6beb49549e0d4,0x721991dd9091d]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x9 : List (List Nat) := decS stop_W 17 [0x7396a18663702ac6,0x392963040d119863,0xd659707a11b66370,0x30d1985305297ba2,0x1a4607a41d9bc621,0x9c3b03956c910d02,0xc07a163739189a63,0x3956670fd0216672,0x2466fb024533b0b9,0x904ca9ba66ca8a0,3]
set_option maxHeartbeats 0 in
theorem stop_I5x9 : LevelN true stop_T 5 stop_D5x9 := levelStep_fast (nl := 75) (nx := stop_X4) (decH stop_P5 34 [0x920bdaaa390dbb3d,0xb0da1d20a1d3c3b9,0x3d81dcc20d9b6902,0xc4313131fbbbc]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5 : List (List Nat) := (((stop_D5x0 ++ stop_D5x1) ++ (stop_D5x2 ++ (stop_D5x3 ++ stop_D5x4))) ++ ((stop_D5x5 ++ stop_D5x6) ++ (stop_D5x7 ++ (stop_D5x8 ++ stop_D5x9))))
theorem stop_I5 : LevelN true stop_T 5 stop_D5 := (LevelN_append (LevelN_append (LevelN_append stop_I5x0 stop_I5x1) (LevelN_append stop_I5x2 (LevelN_append stop_I5x3 stop_I5x4))) (LevelN_append (LevelN_append stop_I5x5 stop_I5x6) (LevelN_append stop_I5x7 (LevelN_append stop_I5x8 stop_I5x9))))
def stop_X5 := toC16 stop_D5
set_option maxHeartbeats 0 in
theorem stop_N5 : 305 = stop_D5.length := by decide +kernel
def stop_P6 : List (List Nat) := [[1,2,0,16,6,3,5,8,10,13,22,11,26,30,9,28],[34,4,36,48,27,18,31,45,50,46,59,81,52,55,20,169],[818,691,35,66,29,114,76,774,61,32,100,54,42,761,690,74],[730,781,103,79,94,696,105,117,782,681,97,80,838,152,950,827],[797,189,37,790,124,886,942,734,38,940,101,99,764,676,944,867],[217,951,656,759,829,698,910,675,692,163,820,12,767,695,768,106],[901,913,697,953,904,724,897,722,855,763,941,116,932,109,115,907],[745,788,712,852,804,883,808,921,685,830,895,859,134,179,51,862],[111,911,159,900,856,668,165,663,848,71,849,854,832,17,880,674],[684,659,686,858,216,662,772,214,823,839,789,894,723,813,725,750],[687,735,729,930,160,918,678,736,742,706,937,760,683,672,98,84],[754,881,748,841,943,228,746,740,727,699,213,935,718,947,709,720],[958,661,834,891,816,660,167,280,783,909,664,752,890,792,107,807],[250,809,850,851,845,899,931,741,269,795,803,877,796,934,896,846],[946,865,869,870,872,905,875,157,853,925,876,776,868,155,610,130],[688,903,738,819,755,669,657,812,882,756,671,702,915,860,770,887],[898,56,199,842,929,172,906,673,658,800,822,753,670,276,815,769],[936,833,679,821,844,765,806,747,786,708,884,715,892,667,24,205],[732,186,957,840,236,680,682,831,713,939,87,938,164,817,814,700],[879,701,954,710,704,864,801,240,916,917,799,920,825,945,902,863],[949,677,739,96,666,757,773,758,90,693,694,885,922,194,780,888],[794,810,889,828,798,787,705,281,952,726,176,82,92,731,655,733],[924,737,716,717,204,928,873,824,933,923,878,926,948,893,244,665],[86,847,956,802,237,711,273,927,843,190,749,175,209,703,835,15],[203,793,235,866,871,110,836,278,861,112,914,389,743,242,857,959],[689,371,483,653,775,60,584,126,784,243,643,543,565,57,220,221],[751,762,837,811,411,577,636,339,714,353,566,912,367,478,400,826],[441,625,620,766,219,582,215,355,362,919,321,791,648,366,482,627],[707,104,146,351,519,537,485,805,719,586,630,785,777,778,363,874],[173,779,475,520,639,728,637,771,223,357,489,590,533,611,377,908],[626,549,623,649,588,629,262,635,23,144,598,380,955,592,651,617],[382,506,744,462,336,644,352,422,222,535,618,609,585,593,621,544],[721,418,539]]
def stop_D6x0 : List (List Nat) := decS stop_W 32 [0x241dc65904891196,0x14b7309703918763,0x3db0242973097039,0x2d196602a944a176,0x902462d9a6993246,0x20d730251a407d79,0x97673b0216637021,0x39518497670211b4,0x1869730529f98637,0x87673b02417e9725,0x9024297638a0229,0x497602ea103d62a3,0x9721873795a9ba1,0x3917309702296e93,0x66701f96966376b0,0x22983d876021d969,0x4697302529dc6630,0x10d0251a4730251a,0x10a7ca3702529799,0x43a1d94973097394,2]
set_option maxHeartbeats 0 in
theorem stop_I6x0 : LevelN true stop_T 6 stop_D6x0 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 139 [0x3dc3d62504040404,0x291291030d694e0d,0x7ad298298298291,0xda4e9ad8ad490106,0xad05f3de3d0badaa,0xdb4eead1daddabbc,0x50d7a40dfad0daea,0x39909990999cb04d,0xedb14d00bd539909,0x60d34d531924d3c4,0xbd891717172bd1bd,0x3d93ea5bd44d4bd3,0x70d54d02363d9c3d,0xd20a270d0a20a202,0xde4e65d4e1710a64,0x9590d0980d74d36b,6]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x1 : List (List Nat) := decS stop_W 32 [0x395acd76021a4496,0x96c90241696370b9,0x2eabcd176039416,0x41496306a4ba1663,0x41d660241cc66792,0x96637db218760241,0x6023a1696305429f,0x3028c46603941496,0x411965907a411966,0x9072d419a699372d,0x3039186637921869,0x3a1f97672186966,0xd86636b041f97637,0x6606d02186630294,0x25ea2966e9021eb,0x417d173025a92963,0x6027a41d94976302,0x9748910a763021a8,0x6721849630]
set_option maxHeartbeats 0 in
theorem stop_I6x1 : LevelN true stop_T 6 stop_D6x1 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 176 [0xfaf4e4b98bd7bdb9,0xb78282829bd0905e,0xdfb72784deb7027e,0x40c90c91a4d0c94,0x25e28215e40f901c,0x139909996a0d8282,0x90b0f90b4d17135e,0x1629b9529540f90f,0x14b0d141c4d41414,0x22c528282828ba14,0x19e4d192190d4d3c,0xd74cf4d624c2702,0x516353530d0d05dc,0x45e3093151515151,0x353515d5cbbdabd3,0x1b6c60501b70cbd,0x7af0d0cb1be0d8a]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x2 : List (List Nat) := decS stop_W 32 [0x4193d7c9e902186,0xb763aa0248b7632b,0xd02124d63aa0241e,0xd166302190d876cc,0x252986973703931,0x242973702561d63,0x1976024186973097,0x3702592d637023a1,0x429d973025297b87,0x9760241eb4976302,0x2417b876023a184,0x248b632b02411976,0x1a7624a119496630,0x794104d610d37025,0x8917596708916309,0x3702119eb7596704,0xdcd256370395b16,0x25187370396a1637,0x9737039419a7372c,0x5967021d]
set_option maxHeartbeats 0 in
theorem stop_I6x2 : LevelN true stop_T 6 stop_D6x2 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 175 [0x12101d121ea01d7c,0xe9fbd502ebd0dbd4,0x11d2cde91cd8c0cd,0x212912913cd2cd3a,0xd55989208925d051,0x5d2396921d389335,0x21d3919c631d72b4,0x398959639894cd39,0xe8a1c5cd455e55d5,0x61d65d51d41d1665,0xd40471d9c616cd70,0xe995e8c85e75e181,0xcd8c8cd75d7cda5e,0x98cbcde9acd8ce99,0x1dcd29ccd0ac291e,0x5e0492790b5e585d,0x45a5d05095d490c,0x79161a219cb5decd,0xfcd0930930936920,0x59c5d50d0dd20d5e,0x1d1b1d49a1d0791d,940]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x3 : List (List Nat) := decS stop_W 32 [0x95b4173703941197,0x87370396a4173703,0x21d987e93090229,0x976023a4a14976e9,0x5daa94a763020b1d,0x2517370b95fa6302,0x37793951744d371c,0xd782d3703951799,0x22984963025298e,0x4a49663024127d76,0xd7379510a86602da,0x51fcd8632541dcec,0xa7602a937d149730,0x251aa963a0d70251,0x1f986c96c0241630,0x1697637229863097,0x7039516979b70395,0x1d919739c7025699,0x254762c024163702,0x6e9db0218739c70]
set_option maxHeartbeats 0 in
theorem stop_I6x3 : LevelN true stop_T 6 stop_D6x3 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 131 [0xc50d069a4d2d1d0b,0x9f5d1e5d6e5ed5d7,0x4a34a34ae1d39895,0xdf1d06d34a34a3c9,0xd26d55db92bd5216,0xd36d34db96c1b61d,0xde1db92dd1f5e546,0xd056dccd2963dd02,0xbc2009009266d056,0x4a06e395dd4ddbc6,0xd08282816e84cd39,0x35206dd09a06dd76,0x93cc76f4d586d195,0x2d3a15357ddbad39,0xbd540409dd48dd11,0x6a0dbdd96d39add0]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x4 : List (List Nat) := decS stop_W 32 [0x3024ac66e9024296,0x119497602a94a166,0x8630254ca966244a,0x302429638a529b0d,0x119630254297b7c9,0x7630248bd973aa24,0xd024166024a1d949,0x63054ca9ba497623,0x6b0214976024d1d1,0xdd875967023a1767,0x6db0218497630210,0x47d4975962b02417,0x730979410a660241,0x6703916630263d18,0x7039169b6702169b,0x1697596707a16596,0x9b67039417676b02,0x70394179b6702417,0xf96596707a417596,3193172]
set_option maxHeartbeats 0 in
theorem stop_I6x4 : LevelN true stop_T 6 stop_D6x4 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 219 [0x65a6dec3d5d5dc35,0xe1d294e95cd4b6d5,0x296032d22dbc002d,0xa34af5d14cddacac,0x6d26e390942d0934,0x6dedd09ddd42d09c,0x93e93e9362d52d3c,0x6e465d398959e93e,0x25675dfdd4fc0cd3,0xed891ed0ed852585,0xf9046e4ed4bd3ed2,0x6df0d8a1dadbb040,0xd7a1e0d5ed65049d,0xd0404019f6d019e6,0x9076e866e1c56e07,0x924927d17d490207,0x3b27ed72d1926ed4,0x921217d117d10492,0x8ed49086e0491211,0x4996e104903b0190,0x11914918ad4937d1,0xc0d64d54d79ed47d,0x1921924924219249,0x7dc1d11957d49040,0xa093093141aed196,50933908]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x5 : List (List Nat) := decS stop_W 32 [0x2418799ca0254297,0x76021d98497c9e90,0x1dba170241191b49,0x6596790416305a9d,0xb93957995979541,0x3a0d70b92573a0d7,0x298497638a024297,0x4163021d9ab66024,0x596bb0416596d6d0,0x951dc6305e6d0b16,0x9730b93954697303,0xdb02298730b92546,0xa172a30902298763,0x241199a65965a043,0x6972a309021a4799,0x211981b73725298,0x98496630229d9873,0x17024130d1962411,0x37aa2162a3097924,0x984973700d1f9866,225874]
set_option maxHeartbeats 0 in
theorem stop_I6x5 : LevelN true stop_T 6 stop_D6x5 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 168 [0x7a67ea201dec562d,0x92dced0beda6e82d,0xc050eedded0eda2d,0x3bfed4000db6e053,0x9d6e0fd00d20c6e0,0xd319e6e577d09390,0xd4587d6c1c665d1f,0xda7d97d4543fd52f,0xf6e4141541414115,0xd15ab7d1537d167d,0x8920891ba07e0b0,0x6d696dc7d84d34a2,0xd2f4d1291029141f,0xda2d17e1a121fc4f,0x87d102a5fd6cd0d5,0xfd2902aa2d14b02a,0xd10127e2910bed16,0xdb1d7fbd37e7fd5f,0x1a73cd1a8fd71ab2,0xc2d2d7d690d7d9fd,1734]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x6 : List (List Nat) := decS stop_W 32 [0xdb024176e9db0216,0x4976db02414976e9,0xa0241a3d76aa0241,0x218660a9ba14966a,0x6973703919a666c0,0x3703911963097218,0x93951dd76e972186,0x186ca38a2586370b,0x630242983d7632b2,0x721869b309703917,0x1869663739186c93,0x9697702119696602,0x9660217b86302542,0x2dd02415243a1194,0x2298630903941697,0x976211984963098a,0xa44a4975965a041d,0x730979241cc7602d,0x29e0d7370b3d3951,197204]
set_option maxHeartbeats 0 in
theorem stop_I6x6 : LevelN true stop_T 6 stop_D6x6 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 214 [0xe0d6a0d119119bdd,0x92d140dacd1c3a41,0xfdd18fd1cd47e3a7,0x4edafd32d0dede7d,0x151515bfd5bd0e7d,0xba1d0dfd57ecfd20,0xed2b5defd267eaa5,0xd19a0d525f7dd1d7,0xfd87efa77e652508,0xd0918d56b597e09f,0xe5dbd1955900e5dd,0xe65a7e1a520e1a10,0xea252d7b72d28d30,0xa5b21a28b1a52d1a,0x19e4d19e4d191a21,0xd124c2104d0a190a,0x1240ed2d14c14c35,0x5d59d2de2d2f7d12,0x50e7026d55d61d04,0x1d607060e61d5ed1,0x8d490eba80e70e06,0xc060b7e06baf5d3,0xb48d999b599b599b,0x70e1b0e60d99a0e9,0x6d14b2a36d7a102a,0x1d30d4abd02a12ae,0xec0ef2d2792296e,8157]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x7 : List (List Nat) := decS stop_W 32 [0x97792163051a4f96,0x8cc7309779241730,0x3090ea8916379251,0x7c7021630971c216,0x13d1630977939166,0x99370b9395730970,0x73b025737529f986,0x863097793941739c,0x76302ac866e90229,0x27a417c93024298,0x1a473097021a63aa,0x24190d497309702,0x1869763703911976,0x6373b03951730395,0x3fb7025473fb7025,0x2298699ca0252987,0x976357d02187c930,0x2413dd7e93090242,0x241d912d764d090,0x63028c0b66]
set_option maxHeartbeats 0 in
theorem stop_I6x7 : LevelN true stop_T 6 stop_D6x7 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 161 [0x907907903e0e58d3,0x79d4d266d079207,0x210ac7e120792079,0x79268d79d7e1210a,0xdfdf1d07927928d0,0x906dfa03d19a279,0xad78d86d099fd78d,0x544d88d59539f0ea,0xd6598d7c396ddc53,0x65a8de901e5195b6,0x2d3fd9cd7b3ec11e,0xe321e3793b8d03ab,0xb13d4397921e331,0x3d7ddfbeb7aac8d2,0x7e3ab41e3993090e,0x61ec5d51ef7ec5de,0xb52d23dd8d08e394,0x3e93e923d60d7c37,0x51c90ec671ee93e9,0x629b9529]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x8 : List (List Nat) := decS stop_W 32 [0xd9a799324143d197,0x9379241699024143,0x3910a66304174d6c,0x5737027a11b73097,0xb9257c3d370b939,0x97c93039416c3d37,0x27a4169760239416,0x9496702411969760,0x166e9023a1660242,0x67d241660b1d7a4,0xd4976054d2414976,0x3013d4166024a14d,0xa4637905a9ba17c9,0x35a0973916c93021,0x2191d63097022987,0x8763779039173097,0xa09739417c937241,0x4959938a25298735,0x16c9e90241621198,0x302461d6623d020b,201]
set_option maxHeartbeats 0 in
theorem stop_I6x8 : LevelN true stop_T 6 stop_D6x8 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 192 [0xd243d233d11e21,0x2533d233df2d233d,0xe0b2d27902692790,0x18e91e47dda9ad81,0x48e3909a1e38e28e,0xc92c92c92c9b1ec9,0x4de2d208722bc7d2,0xb91bb96b9c1e31da,0xe41d1e458e151e8d,0x8e4f8d1414ba41e1,0x15a040404104f8d6,0x1e828282828622d6,0xd310d80d302e890f,0xd79d3d10d310d310,0x6978e20792079009,0x27d219d19a121639,0x939d12e2f1d29d2c,0xe056b60d3d8d59c,0xd2aa2d14b02a7fd8,0x28282801d802a046,0x2982982912129168,33432]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x9 : List (List Nat) := decS stop_W 32 [0x9169763a0d021a47,0x9767241849760248,0x90241d9760243a16,0x11b762411984976e,0xa94ba149732b024,0xd462d6602da44966,0x77c0241196993072,0x2951d660263d4149,0x4973025297b63025,0xaa0243a1760218eb,0xb49760243a112d73,0x730258cea660241a,0xd19a79932453d119,0x72d4143d79902453,0x9473025daa969930,0xb1d489163025daa,0xd163703921d166,0xda6370258c637039,0x73025a9298737025,0x7d149763020b15dd,6300839]
set_option maxHeartbeats 0 in
theorem stop_I6x9 : LevelN true stop_T 6 stop_D6x9 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 142 [0x2b74d27ad34949d5,0x1d7a412ae8d16706,0x32d420e611d82d15,0x622e02d30db90afd,0x16a16a16acdd29b9,0x4124153d6a16a16a,0xd399332e53093093,0x1d1b01e650e88e26,0x63d7111d75d4b8a4,0x8290939092915d06,0x9942e299953d853d,0x98e430d398902d29,0x8e8904043b4059d4,0x3692052eb8e8920a,0x389321d36389321d,0xe6bce5d153989596,0xdcd29c8]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x10 : List (List Nat) := decS stop_W 32 [0x91699302453d62d7,0x5bea48917305bea8,0xb92630970b939630,0x4737039529630970,0x70b924730970b939,0xa4d66e9021d96309,0xa916dd4975904119,0x6309a0d021a47602,0x6370b9266370b939,0x93947370b9395497,0x976370b92476370b,0x17b8a2d7602411b4,0xd987302fc4296305,0x3021d91987596021,0xd94970243a119497,0x6aa94ba17602a91,0x2190d75937951863,0x7370b93956976370,0x41d90a7370b92569,0xd1667c041fa6307a,50950676]
set_option maxHeartbeats 0 in
theorem stop_I6x10 : LevelN true stop_T 6 stop_D6x10 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 158 [0xd79d3d79207953d8,0xfd03dfa693968d69,0x9969997909d9979c,0x390979dd8ec3d093,0x9793988d69397909,0x62e411913939d693,0x607d14141414b0d1,0x72e3979d9e8e022d,0xab91e82e4934919d,0x99defd03d89dab19,0x19a1e349349349fa,0x89c0efafcd99a9d3,0x4319349b9d89d92e,0x4f8ec7d31934984d,0xe709e32e44d7af90,0xa82dfc6119359360,0x5022d07d51d81d1b,0xd95d02050a2e3c50,0x2597d5c2dda9d399,0x206906919e69]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x11 : List (List Nat) := decS stop_W 32 [0xf9696999b7039517,0x1963024299a66041,0x54d241197302429,0x9497307dd2411973,0xa0529b0d87672411,0x1d6ca30902298738,0x9604c0d16596018c,0xc024163024ac1965,0x978dd32541dc7c97,0xdd70217309703916,0x2298763bb7216639,0x9a760211b6966370,0x663bb72417372418,0x241198730229198,0x24163023a11987e9,0x602d3d41497673d0,0x41197602a93a1497,0x2487d1197302add,0x720b166c02411963,0x596db02187309]
set_option maxHeartbeats 0 in
theorem stop_I6x11 : LevelN true stop_T 6 stop_D6x11 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 164 [0xd720270d7216d72d,0x373d39932705d270,0x45a3c2e20d3b2ee9,0xe42d0942d140418a,0x523d48d29ec6da0,0x45050505071e53c,0xdecd4d2e4d2e4e94,0x8282c9839e8e2ea8,0x7d24924949e202cc,0x281e03ef2e25493,0xd7b6c53193dcdb02,0x9d03e61717135d83,0x998d383d20d467dc,0x6d46d13e1bd3b2ee,0x51d71d61a3d293da,0x159ee5d4a90a90a9,0x5a45a38dbc90e0f9,0x69059691414162e,1642898]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x12 : List (List Nat) := decS stop_W 32 [0x28c0b6596024296,0x41730902da4a6309,0xbb0241d97635a2b2,0xeb49730241ab1973,0x241bdd197024119,0x7021a47637021a63,0x39176370263d1763,0x76e9702163097790,0xe970241767021869,0x21ab76370393a176,0x2963025b42966370,0x30902461d63026a4,0xcdd4173090292d46,0x241d919497632b0,0xea891630904174d6,0x39166371c216630,0x76370391b2d7c937,0x6d70216637021b2d,0x39417637040d166c,824176]
set_option maxHeartbeats 0 in
theorem stop_I6x12 : LevelN true stop_T 6 stop_D6x12 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 152 [0xd9b9a9b9a9b9a9b9,0x4f6d36596363d93,0x69ec4d5ab7d46c9d,0x5a14b81d29e2e6fd,0x531ed9d35349385d,0xd123e069d674d349,0xad2121e9df9d2e9,0x94d219e2d5b2fb2b,0x631359359357d406,0x1ba4c933e4049193,0x49279e492082d92d,0xa1ad20a89e020a2,0x2d2f1daab1e03d02,0xe02aacc2aa8b2aa7,0xa99e18ed0496ed82,0x497a9e491210a210,0x8baa72adaafad72c,194]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x13 : List (List Nat) := decS stop_W 32 [0x4d11b76302d02417,0x3025e3dda4730243,0x39186ddd30251a47,0x8759676b02173097,0x241196966376b21,0x2298638a25298497,0xa730242989a76ca0,0x4891bc66304190d0,0x252976302181b760,0xd0d30252987e9370,0x98eb799e90252987,0x8737051af9630211,0x3b03951699373951,0x954173fb72c02573,0xd7638a2298633b03,0xa0258738a25298e0,0x163db0211987ca38,0xe1d41a4d76097d24,0x1866790241cc7302,0x1c024141d7596089,6]
set_option maxHeartbeats 0 in
theorem stop_I6x13 : LevelN true stop_T 6 stop_D6x13 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 169 [0x59153e0843e2fd76,0x9a693963e22e3989,0x99a6973e9a699a69,0xdbb049a1d8b29a6,0x31d12140e1c0d67d,0x534d596b83e59d2d,0x6bd18d24d5b9e90d,0xb3d93e6513e23db9,0xdf90f90f90c9e13d,0x53dc1a7a1212c013,0x171d20da8d7c3989,0x9e3e0e358d34b612,0xee9e92e204d8b23d,0x9abb3ea3ef3d20f0,0xea914d0f9eadd593,0xda918d5a9c3ea9c3,0xe0ae5956bd3e5ed,0xd24d6b48d1aed3e0,0x2ae2e6dfc61595d8,0x213ade3e0bbde3e0,0xd53c0505f2df9d4d,0xf3e1ad2025]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x14 : List (List Nat) := decS stop_W 32 [0x52969759670211b7,0x8799e97251873702,0xd243a17edd302529,0xc73aa024119760e2,0x7a41d9660241d9b,0x3914966f1d024559,0x218666b021696670,0x9659607a186f6d60,0x670391696c970216,0xdb02176376b01f97,0xf987637aa0217637,0x637200d186370529,0x29b0d86303900d41,0x973098a024297305,0x21fdd660e2d241d,0xa463025b8c46684d,0x96372119863026ad,0x243a1bc732b2411,0x153a0d051a40ed76,93336532]
set_option maxHeartbeats 0 in
theorem stop_I6x14 : LevelN true stop_T 6 stop_D6x14 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 174 [0xdda47d3ae1b1d490,0x3a139894ae2ea30a,0x192d4fc12dbcd04e,0xda904a94a95cf904,0xc4b7dc1da7da94b8,0x29d1e041429059d5,0xd0bf3de3d0d0eb4d,0xe1c8dcb029db4d89,0xa91a91a91a9715a,0xb1cc2129bd0a90a9,0xb2eb99d0a023beb5,0xd0d0d54df7dcc0af,0xd77cddb171e0d764,0x6d09ffd1712d1a40,0x906920d7d06978d7,0xd9309309206952e6,0xd129171717396959,0xd26ae12a3d20d83,0xc7ae4d2de2d2d1d2,0x6d63e0f914eebd49,0x45ca58ae5]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x15 : List (List Nat) := decS stop_W 32 [0x4c2d297672119496,0x417607a41bc63025,0x6371f98637971d05,0x4119879b37790517,0x497c970241697372,0x6b024149767023a1,0x2414976ca0242966,0x762b0241b4d762b0,0x9169710d309021a4,0x566024176d667028,0x3726a418735a70b9,0x94149767023a1697,0x4766b02416976703,0x229198735a70b95,0x241732b0241d9763,0x306aa9ba16596aa0,0xb95682d309792417,0x637790b954737790,0x902542973022989a,0x3027ae1d41799e]
set_option maxHeartbeats 0 in
theorem stop_I6x15 : LevelN true stop_T 6 stop_D6x15 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 155 [0x1d6d0c8d18a0cad1,0xf9024ec1e398959,0x9ae05c8063df924e,0xe86d0fdfed34ea2e,0xd0a244e20a208d44,0x216d8927d28d02d0,0xd48a650c5b31d26,0xdb990d30e77d541f,0xf9141d6465c2e62,0x14e033e110e6481d,0x4040aae22bd9d80d,0xdd3899958d309d99,0xb0b14d05d94d7995,0xd5639d0971c0d70c,0xd8cdeed4611de936,0x2ed3a141b8d401b1,0x9dcae27923bd0bae,0xdb9d06d0919d68d6,0xb0e3b3d73d399388,1289708]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x16 : List (List Nat) := decS stop_W 32 [0x722986372c058917,0x297e937039517309,0x410aab7ca309024,0x1697593097941663,0x67027a1697670239,0x27a1d97637024297,0x19767021d9497370,0x6024103d66302429,0x51a69762a9119496,0x7371c25141d73702,0x951cc73779395149,0x63703951e5d73703,0xa0d02547604ba149,0x863f1d05489610d3,0x376b02119767c021,0xa9ba16673d02186,0xa7302e1d41eb7309,0x96721863026ada44,0x8697375151df9875,0x3024291987997251]
set_option maxHeartbeats 0 in
theorem stop_I6x16 : LevelN true stop_T 6 stop_D6x16 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 140 [0xd69d999d9a5d051e,0x5927f9db3d7b9976,0xeae97d63d062ddae,0x2ba9d2000d2034e2,0xd45d31961f2e0172,0xfaec1d3a54ec9db2,0x729e9e8d56140d3a,0xbfdac12982978298,0xe0dd1ad3d9d14dd0,0xf9e7d12e29db9da3,0x4040449d540f95a0,0x11910be19119059d,0x90a90a912d6d9cbb,0x202e04ad64e6a90a,0x191be1901959153e,0xe5b28901991d0190,0x87d83d63a6d04]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x17 : List (List Nat) := decS stop_W 32 [0xa193d7309021ed46,0x73022ed1a4663043,0x429b0d663043a1f9,0x8c46302fc2986305,0xd730902da4630902,0x24ed4176302413e,0x41966302ea3a1763,0x6309021a86305ed2,0x59048916302fc1a4,0x29f96370b95f96c9,0x79b0395416973705,0xb025469903954169,0x21863090261d863f,0x6596041ab6309a1d,0x97921863054ca9ba,0x18699792541cc730,0x37021191b7309039,0x456d163090294d86,0x1963021a49a65960,3154340]
set_option maxHeartbeats 0 in
theorem stop_I6x17 : LevelN true stop_T 6 stop_D6x17 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 145 [0x3d93d93093c93d93,0x6a46a5a136593659,0x3d3cbd3d93d936a1,0xd043d05ad2be04,0x909995ad05ad043d,0x939909309399099,0x394399dd43940c23,0xca43e51d91d91d9,0xdca45a7dca57d545,0xf1e4ad3963de1ec4,0x9ab3ed64e89ab1ed,0x2d202023ed90d90d,0x2ad206973e69069f,0x63d93d931da2112d,0x310d30c950c95053,0x74e38bd434]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x18 : List (List Nat) := decS stop_W 32 [0x33d4163026a1a46,0xc6596041d9fa7596,0x63725b186309241d,0xe902411963726a18,0x251873025a7d1a47,0x63792419a682d379,0x604190d637926a41,0x229631c24119659,0xf987637211987637,0x63039419a6e93751,0x24120d730394119,0x2298730396a41663,0x7e902119863098a0,0xb2410a7ca38a0254,0x1965960292d46632,0x3bb241196067d241,0x21a463040d41196,0xeb76e9702187610d,0x636b02187637021]
set_option maxHeartbeats 0 in
theorem stop_I6x18 : LevelN true stop_T 6 stop_D6x18 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 188 [0x904ca40ca404ca43,0xd06925906920654c,0x193d150d259059c2,0x93e20266d7bd3942,0x204be203be206ad0,0x4c9425d95d5be4c9,0x90d53f3e246be13d,0x8d126160ad3579d3,0xb42406ad06ad200,0xaed54e082424b5d4,0x6b396959c90c90c9,0x93d121a3d93d98d1,0xb94b94b9477d5212,0x7be1f8d141414b94,0x484e4243ad84e104,0xd8be45a4c940b0d2,0x49d85d5ced44fd2a,0xe9ddc4574e80db94,0x71dbb6da3dea2192,0x12f0d611a8a]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x19 : List (List Nat) := decS stop_W 18 [0x229869937252987,0x2987632b02187596,0x2a941194973026a4,0xa4a7305a94aba176,0x66c702163025e3dd,0x72189a666c702417,0x2c02166370391873,0xb2986672c0241767,0x63025c2d29873025,0x25b8c0b63026a298,0x3026ada4a630]
set_option maxHeartbeats 0 in
theorem stop_I6x19 : LevelN true stop_T 6 stop_D6x19 := levelStep_fast (nl := 305) (nx := stop_X5) (decH stop_P6 94 [0xb9a9b9a9b9a967b3,0x1d1a41d502c1b9a9,0x4138dacc2d59157,0x895932d04ad42e14,0x504925249db3dd39,0x1d73d073db3d2024,0xb9be2f9d72e79d0a,0x1eb3e8ddfbd1d8bc,0xedabb91d9ed03b04,0x9b39b0491d0a5d61,0xc2d591dd53989593,2701374]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6 : List (List Nat) := ((((stop_D6x0 ++ stop_D6x1) ++ (stop_D6x2 ++ (stop_D6x3 ++ stop_D6x4))) ++ ((stop_D6x5 ++ stop_D6x6) ++ (stop_D6x7 ++ (stop_D6x8 ++ stop_D6x9)))) ++ (((stop_D6x10 ++ stop_D6x11) ++ (stop_D6x12 ++ (stop_D6x13 ++ stop_D6x14))) ++ ((stop_D6x15 ++ stop_D6x16) ++ (stop_D6x17 ++ (stop_D6x18 ++ stop_D6x19)))))
theorem stop_I6 : LevelN true stop_T 6 stop_D6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I6x0 stop_I6x1) (LevelN_append stop_I6x2 (LevelN_append stop_I6x3 stop_I6x4))) (LevelN_append (LevelN_append stop_I6x5 stop_I6x6) (LevelN_append stop_I6x7 (LevelN_append stop_I6x8 stop_I6x9)))) (LevelN_append (LevelN_append (LevelN_append stop_I6x10 stop_I6x11) (LevelN_append stop_I6x12 (LevelN_append stop_I6x13 stop_I6x14))) (LevelN_append (LevelN_append stop_I6x15 stop_I6x16) (LevelN_append stop_I6x17 (LevelN_append stop_I6x18 stop_I6x19)))))
def stop_X6 := toC16 stop_D6
set_option maxHeartbeats 0 in
theorem stop_N6 : 626 = stop_D6.length := by decide +kernel
def stop_P7 : List (List Nat) := [[0,1,2,6,3,8,5,13,4,11,16,9,12,10,31,7],[22,35,24,37,20,18,36,28,38,48,55,33,30,17,42,46],[57,44,34,51,32,64,45,50,14,70,19,21,98,67,54,39],[87,75,66,26,91,130,72,109,23,83,108,154,121,1084,123,56],[1261,863,53,15,62,936,110,169,59,119,86,101,179,103,144,90],[718,96,650,84,60,92,881,880,104,1086,231,945,1195,223,71,224],[220,1226,1236,689,767,660,120,153,82,222,785,125,1235,1026,1272,162],[1141,1130,1152,1245,95,940,686,1213,29,1088,178,1083,128,273,68,221],[177,134,933,676,657,1225,196,706,846,667,150,251,1139,248,249,900],[1037,717,685,126,729,865,1220,1223,704,234,905,719,1260,857,1051,883],[803,1000,884,1064,734,1065,1090,728,1070,1085,1168,1024,1263,137,773,1116],[1197,261,230,330,1175,1244,789,894,816,1101,743,742,1053,1019,934,977],[976,775,864,61,1142,675,915,1075,1109,992,705,919,931,193,913,241],[253,1137,1273,1132,170,1063,232,855,774,1105,158,191,233,1052,1120,844],[1122,257,658,701,1268,687,1262,1077,845,871,690,1217,693,247,699,672],[696,40,944,1234,655,966,1016,1017,166,1008,892,107,896,1047,897,1048],[1172,820,821,759,1189,727,255,346,995,817,996,744,764,834,825,923],[735,948,841,961,758,965,245,762,777,807,730,779,1013,812,907,783],[1165,837,967,920,1115,1271,1270,853,1119,1039,63,716,808,798,750,813],[656,181,1265,860,1030,958,1158,835,874,25,274,970,971,754,1087,410],[869,843,885,1108,791,678,873,939,1214,814,1176,1004,1110,715,151,1021],[173,1135,1264,1177,1061,914,1005,1123,932,937,41,839,1233,477,1143,997],[198,969,161,571,684,640,1062,1173,1074,1257,737,1131,112,1211,1149,748],[1112,1117,1154,1106,146,156,438,1103,916,666,1025,838,669,661,962,911],[702,836,662,963,912,703,879,829,733,947,1160,852,772,1231,195,677],[1118,1076,797,1190,809,1113,889,1246,708,1155,831,1216,1241,694,695,697],[1250,184,659,848,1006,946,698,679,921,1078,712,972,713,673,185,710],[769,439,386,959,909,365,984,709,681,707,711,782,847,1252,1192,700],[794,757,771,740,1089,1181,682,188,968,469,804,725,731,780,840,755],[983,875,951,756,793,786,271,265,760,1182,493,745,747,564,887,211],[749,1247,751,1248,922,752,753,732,956,1278,1079,994,736,849,1279,999],[950,1280,766,862,638,805,1140,1007,776,888,246,761,806,867,810,811],[790,1188,1121,668,726,832,1114,1036,796,259,1204,910,941,833,1038,800],[1097,824,1145,1178,1010,724,218,1274,1275,1029,349,924,605,830,827,955],[1276,1267,1180,739,1128,1129,264,1134,957,1159,895,850,975,952,964,207],[854,856,866,868,1056,1057,978,987,1162,79,989,1002,979,988,1151,1003],[981,990,1163,982,991,1156,826,1043,208,859,1094,293,929,741,1050,886],[891,1198,1150,448,77,954,899,665,901,1091,670,1093,671,1080,1157,1028],[397,998,1126,1111,925,1228,1194,943,1259,1230,613,1049,201,180,1237,1055],[1171,1221,960,1044,373,927,414,1072,818,942,461,1232,980,1169,1212,1239],[1161,1001,1082,1242,898,467,378,1033,1107,1146,1011,1193,1099,275,692,1266],[1167,206,1215,1104,197,1253,1170,815,487,460,1243,953,1202,383,574,1023],[1174,1027,1187,986,394,1166,302,1081,1045,1179,614,1229,1240,1251,872,1015],[1164,229,375,85,1186,1148,1054,1153,1144,1058,1031,1059,1042,1254,801,876],[210,935,624,1068,372,683,938,904,569,1255,1224,1125,396,329,1191,622],[1205,1206,882,1227,1219,243,1183,1209,419,1009,647,1040,1041,1100,1102,828],[470,1096,401,391,451,568,554,1069,557,926,407,819,795,674,1238,94],[1196,599,601,541,746,548,442,1256,906,417,723,581,1138,870,547,453],[1218,552,1277,309,1269,1185,634,292,435,486,492,799,570,499,973,861],[784,606,449,387,491,408,1073,563,538,646,893,300,361,721,738,851],[722,332,530,333,1136,792,480,822,688,858,917,823,918,168,974,928],[788,1095,607,334,481,890,778,781,680,993,802,488,297,384,433,463],[1071,1098,1258,76,510,555,437,616,1032,412,413,521,527,642,908,458],[354,466,446,1067,612,664,1249,393,390,1133,202,663,1210,1012,1046,591],[531,1018,536,474,497,1092,902,381,903,430,1060,720,1147,949,1066,1022],[1200,1127,47,395,1201,842,69,562,512,534,424,406,278,583,600,514],[542,1203,878,350,359,787,1020,768,172,428,579,262,572,641,1184,1208],[714,421,1222,930,770,985,545,559,385,370,608,215,877,1207,765,479],[456,691,1014,1124,763,402,183,89,504,114,578,1199,388,364,445,403],[286,1034,1035]]
def stop_D7x0 : List (List Nat) := decS stop_W 32 [0x70211b7309702187,0x1869737251f98763,0x9730970214b73725,0x9324119759602411,0x97c99902419a7c99,0xb8910a73054891f,0x97630243c1d98305,0x30241d9883725184,0x1d98309020ad4176,0x5c025417630241ad,0x97305a9ba14972ad,0x376b021730251a44,0x6b024183751f9866,0xa73039541697637,0x925414973054c0d1,0x1e5d7302541cc737,0x730254141d730254,0x541f9873025413ad,0x10a730541f94b730,0x3039541497309724]
set_option maxHeartbeats 0 in
theorem stop_I7x0 : LevelN true stop_T 7 stop_D7x0 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 484 [0xb3d13c01a3d93d3c,0xa505d3d501016c3d,0x56b69d59d5e90f3,0xca9f2ee2e5d3da95,0xa913e581da903e54,0x70171679d1717a95,0x9d50d05817171701,0xd533e50d23e50588,0x2f90f2e3d589d50,0x3232323232699d02,0x23230a0f212132b9,0xb20b21a9d3232313,0x2043e209020202d,0x2aa073e2063e253e,0x90993e490910983e,0x94909b3e49a3e094,0xb83e49091c3e4910,0xdd3e3b0693b03b03,0x3b03b013b013b060,0x3f903b0693b0e3e,0x9f3d040691d12905,0xf3e204d70d012902,0x11a0f6526504e14d,0xf95f91c9101c91c9,0x202828282809353,0xd08b9d07b2a0f05c,0xa0f05c3a0f014e80,0x934e1a1924e080d4,0xed91945a0f191b41,0x54ec9d19d9196c44,0xd84e74e64e13a13a,0xe90de9dd9d7ca990,0xd6a0f90da4ea994,0xd5a9c4eb4e90d59,0xdd4eeb087a0f0a99,0xf9d24deb08e4e024,0x9e9d5034d24deb08,0xd505e365a9f4e35a,0xd58505854d569544,0x4d0ad64d50515e44,0x1b4072ad25e1ad55,0xad0108a0f0435e10,0x4904909a0f4908b3,0x242424045e490490,0x232355e20202aa0f,0xd65e71723232323,0x7076917170717176,0x74de907070707575,0x2a94d0184d291e91,0x75e108069504ad01,0x8b5ad0108b08b0ba,0]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x1 : List (List Nat) := decS stop_W 32 [0x241882a309024188,0x6370214d51763db0,0xa1d0251876024169,0x5a91873025ea1873,0x3d73025ea14b7302,0x790251873025ea10,0x2518730f5d254173,0x187302541dc731c0,0xa0f2d518706d3025,0x414969902419a635,0x1966024112d6c902,0x6b5d241496590241,0x8c1d73025a944a18,0xc87c930218663021,0x9024122d730251d,0x124d663024c0d173,0x186637041f976302,0x1730902ea166e902,0x902a91630902ea4,3]
set_option maxHeartbeats 0 in
theorem stop_I7x1 : LevelN true stop_T 7 stop_D7x1 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 414 [0x4d95e0289085e6ad,0x86f9627ad63a5e2a,0x980b5e129ba0f829,0xad525b0818081816,0x2b22b20202502028,0xc4db4d5b2509ad5b,0xf5e02e5e5d5ec5e2,0x23923906ea1d202,0x292026d4d2392392,0x818129018116e298,0x129069136e26e290,0x5727257206918169,0x46e2525252525252,0x56ee4d139139139,0x13901a0db1d1a0d,0x1801690139139139,0x9060390801ca0f69,0xad06039039063903,0x24242466e242406a,0x1076e17170171717,0x86e2baa186e0da0f,0x96e0aa1aa1aa1aa,0xe0b6e49a6e096e06,0xa0f10bd6e12323c6,0xaa1aa109bad1c6ee,0xde6e4c1d1829cad,0xf24066e4f4d0404b,0x5d1dad040404fa0,0x905d0f925d8c015d,0x6e2960f90f90f90f,0xf0290606290606f,0xead03fa40401010b,0x60093261b0f0096,0x7e34d050fad08a5,0xdf4e0bd50505d1d5,0xd35d791bde1d15d1,0xe27e217e79055d45,0x90790790790e1d37,0x9c29c47e25d20207,0x5d1892901065d129,0x1057e12901018906,0]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x2 : List (List Nat) := decS stop_W 32 [0x240b1730902a9417,0x1a66302434d17630,0x17370251a4737025,0x3790541730979024,0x51fa7302414ad659,0x73091c0241737039,0x70231d1663021cb8,0x111d7370231d4173,0x737025180d737025,0xc0254173702542d1,0x2541763021d98732,0x760244a149735ad0,0x71c251636ad02541,0x25b163024116d63,0x13d51637026a1637,0x11973702419a7370,0x1737025b41737024,0x2529849737026a4,0x30254290c73]
set_option maxHeartbeats 0 in
theorem stop_I7x2 : LevelN true stop_T 7 stop_D7x2 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 433 [0x60901012a1890129,0x32677e096060967e,0x20243046087e2606,0xbd97e1999c0d2424,0x2bda7e191a2bd192,0xe994bd3bdc0d9919,0xb1a1bc7e1a191bb7,0x1a1b1a1b1ac0d1a1,0x5bdab1a41a1b1a1b,0x41bd3e1a996bdc0d,0xe0dd0d1e7e1d7e1a,0x2a012a75de4d1f1d,0xd185d0402b0f0101,0x3b0f9bd0fb8bd07b,0x1f0d0164b0f0105a,0x8f0d0169181baf7e,0x915b0f0801f0dabd,0x8e79079018995d18,0x18e279bbd0790790,0x928e016b0f16008e,0x3908060390639013,0x802020229cbd3920,0x8062906062962390,0x806392938e39060,0x3dbd7b0f3dbd3039,0xe2313ac3148e3131,0x678e02d68e5ebd58,0x24cf9279079ebdf9,0xd7902dfbdebd602d,0x7f902d1cdf90cd02,0xc1d090752bfa5070,0x98e88e096112dc1d,0x8e49a8e10c4922d1,0x90806039039c8e1b,0x90808a5de8ed8e03,0x19e6909ef8e06906,0x9e01291019e06326,0xe91d39e0129132d2,0x995a59e49e8b0f49,0xd42d169e015a75a0,0x22cd42d89e79e052,0x62d0db2323a981d,0xe72da9e99e82d72d,0x1032d1e912906eb9,0x92d1290e912ac9e0,0x992d75ed9e01091d,0xd91949b0ff9ee9e1,0xd91aef3d291960ae,0x619bc3919393cd19,0x19391939192ae]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x3 : List (List Nat) := decS stop_W 32 [0x4184972a30252987,0xa7309a1d02417602,0xad0251630258c0b0,0x97305a94ba149837,0x24116d73025da4a4,0x5179b37039517630,0x9b37025179937039,0x241885937039517,0xb830254186983097,0x241198309702414,0x189b370395418637,0x7025418993703954,0x96593703954189b3,0x302542973000d41f,0xb4173025417b88e9,0x7305418ad62a3025,0x251a4723d302541,0x1765d305489172a3,0x231d41730b1d5489,0x6983702529872a30,0x30239541]
set_option maxHeartbeats 0 in
theorem stop_I7x3 : LevelN true stop_T 7 stop_D7x3 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 395 [0x1d4846464cd47a84,0x6111d8ad3ae14290,0xb5d21d16cd5cd11d,0xcd70d21d111d4ae2,0xb0f29cd8cd10cd27,0x9acd7d920d4d262a,0x9d97d9709d965aed,0xa091691091091d90,0x7ae4a80d6ae8b9d4,0xed94bb0fccdbcdd9,0x239ae09d909d968a,0xd799232323232323,0xbaecae5abaeaaedc,0xaeae75a75a099dae,0xa0fae5acb0fecd05,0x1c5d09b01be0be75,0xd08ecdeae2be0ba0,0xd3be2dcd085fcdd5,0x99202027026920dc,0x99010dd010db0f07,0x1e929e5d0505a070,0xb4d025025b4be506,0xb23232a927c0e926,0xdd032dd21dda2d06,0xe075709932320a93,0x5d085d5d0525e35b,0xe070990852ad0baf,0x314dd5180207076b,0x48406d8401b2d151,0xa47dd8466dd465dd,0x3ae518297be14297,0x94a092020202eb0f,0x242477e204209b90,0xfb0f8dd41a41a424,0xc0f4b41a41a41a4,0x8be31c0f306904b0,0xdd34a3694a35a34a,0x24242434a3ac34a9,0x91906d8639293924,0xe9be826d16d93d63,0xbbe01df3d36d4ab,0x49add05bcbe50fb]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x4 : List (List Nat) := decS stop_W 32 [0x2d18730510a8c1d7,0x9763027a1876302f,0x3090241735a02542,0x4172a3025180d7e9,0x766c024169ad3025,0x25151d630254d1d1,0x51697303951f9630,0x163725191d699702,0x3025290c873702fc,0x3db0218763020b16,0x3024187630242966,0x918763024124d7c9,0x4175967021663028,0x76e9024187596702,0x30902187632410c8,0x3a187630241eb72a,0x173025ea0b176302,0x48910a73025a94a,0x3703953c17309]
set_option maxHeartbeats 0 in
theorem stop_I7x4 : LevelN true stop_T 7 stop_D7x4 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 487 [0x179917b1d1776e17,0xe00a00a00a017017,0xa600a02c0f20adb,0xabdd00a9c00a00a0,0x46d19d97d97d9100,0x24242424c2d20202,0xcdd0303c0f242424,0x904034940edd4ddd,0xe356d49040490304,0x8b104c0f2b492beb,0x2910199129fbe010,0x200ce01019919901,0x76dfcd066d202020,0x6dbb242496d86d02,0x169bb69bb96d86d9,0xe193901691690129,0x191ce619391939f6,0xf263ce02ce091939,0x7ada4d4ce60095c0,0x9637ea6d27ef9fdd,0xa6d5ce079079a4df,0xcef96cea6d4cf979,0x97919419b0d6a6d7,0xda4ca9ce41948ce1,0xac6db6d791946c0f,0xca0ed19f3eda419c,0xa196cdca19791979,0x5d6cabceaced6dd,0x9c2df6dcc0d6de6d,0xf90f98ccc0f905df,0x1ed0960609f90f90,0x3260609361ed609,0xd0404b0d2ed40406,0x7d0cce240edd4f4,0x4e31d3ed0dd1dce1,0xddce16bece1e2e28,0x24ed31d17927d117,0x1796ed18a4dd15ed,0x6dd46b148efce323,0xa5e240437d794e1d,0x968e24045d35d794,0x47ed0640def6d047,0x891de4cd6040dc40,0x8ed7c0f43201de02,0xd37c43032b3a9343,0x92de4a94f943f9b5,0x79f940aed9ed794f,0xd809f94bedf97cd4,0x9181091698109ac,0xb9d1091ccdbcd091,0x2a13de12d0910918,0xde2a08c0f165d891,0x9c0f084d75d12a13,0x4de69080ba28e18,8]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x5 : List (List Nat) := decS stop_W 32 [0x2542973705126d6,0xd17372541849837,0x35a025298737025c,0x5a041630243a1d97,0x69835a070d546596,0x9054891730254891,0x50b1730251dc6995,0x987370254a173702,0x25290a87e930252,0x94962a3032d24173,0x730258c40a762411,0x9024173025da449,0x62a30902489186c3,0xc37025173033d241,0x72518737032d2167,0xeb737032d241735a,0x2a30254297630218,0x90241763db02417,0x41763aa02417aad3,57487397]
set_option maxHeartbeats 0 in
theorem stop_I7x5 : LevelN true stop_T 7 stop_D7x5 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 416 [0xa390169010691691,0xa397a397a397a397,0xb6d6e5d7a397a397,0x4a4be7a43965e7a8,0x8063921d4a92d65,0xedfa3419d97d9739,0xc0fd2d345ded343c,0x5de1fed2eedead1a,0x94a094a84a0910fd,0xd0495bd7e0fb04a0,0x9bd04b0bc0f04b9a,0x11fd04be2d0104b,0x60606292fd629601,0xfd629606080674d0,0xd840608060606293,0xfd8461bd464fd406,0x976ded9742901d45,0x9d9719d967ded97d,0x490497497497071,0xe9de8de16fdf2d27,0x236fdcc0faaadec8,0x9aa7fd3136fd1323,0x709d96bded9acd7d,0x9ccdcadd909d97d9,0x96cded939d9dc0f3,0x2ec0f298e09d909d,0x8fd85e8dd56d2020,0xede0361c60dde9a0,0x2690699fd2fc0f02,0x8180180199129120,0x818010d0f8069181,0xf408010808102980,0x4aed9ed794b0d1d0,0x4f917e7c4f94049c,0x84f9403df9fde479,0x47a4847a466ad47a,0x3f93f93f93fdda4d,0xf491496303f94ae,0x491491049614912d,0xd55d0f4d0f3d0f10,0xed41df915f969d59,0x1ee41d0ee1313f9c,0xfdafdf92ee41d5f9,0xff941d16d0f41db,0x242420424f941d7d]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x6 : List (List Nat) := decS stop_W 32 [0x5417c999302462d7,0x8763701f96997c02,0xa30250b17e937251,0x80d72a3bad024172,0x30250b1736d30251,0xc9993024143d823d,0x9702173058910a87,0x196370219a6d0d30,0xa76021849637021,0x254294973025429,0x10a763aa0241d983,0x637243c17305b489,0x37070d2566372186,0x70b9256370b93956,0x3954737070d25473,0x97370b92547370b9,0x24a14963027a41d,0x4169830902416976,0x638a252986997025,96478488]
set_option maxHeartbeats 0 in
theorem stop_I7x6 : LevelN true stop_T 7 stop_D7x6 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 442 [0xec4909ec49ec49ec,0x49ec4ee49ec493ee,0x8d0f93e49ecaa43e,0x2047d20204b9d0f2,0xcfd34d0fad05a020,0x4084106ad1d6a74e,0x6933e4e4e8645d46,0x4242424242424240,0x24243ce242424242,0x63e5ee4909490924,0x3b9913bad0fb3eaa,0xe0b1d13b013b13b1,0x7d289059e208906e,0x2d7ee169e0120205,0xb281d2cda9062d05,0xe9ee82d8ee062d0d,0xd11d9c111d18adae,0x1d16ce2fde70d13c,0x6e7d97d9efddfd11,0x19d9719d96beed91,0x91936e7a1939bd0f,0x9d929196ceed9193,0xf14dced25f96cd1,0x1dd0f3f90c3f95cd,0xc4012a077d67d12a,0xc646a06a47ed6a4d,0xc7945dbbdc7987dd,0xd079097d79dc7adf,0xdbb079079bb31d34,0x199016bb5fce9de3,0x99eeedeea7d01829,0xed0f7ffdfee99f0d,0xe1e0f70e0f1afd0f,0xfe1a1fe0be0fe70f,0x9f0d994fe3fea7d2,0xa7192e0f7ffd5fe9,0xe1a1971973e0f191,0x10818298199816f,0x79971a71a7082918,0x7d7fe1a71a71aabd,0xa3700e1a9fe78fea,0xbd79971a71a715e1,0xea7dafe1a71a71aa,0xe1a3700e1acfe7bf,0xa1ee30a030a30acb,0xe0a0cefe310edfe0,0x112d09140e30e320,0x495e0f19ae094e0f,0x202ffe2ade16e0f,0xadb7d576d0a1d202,0xe000f7bc7bc7502,0xe0f7a47e0f7100f5,0x12918188]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x7 : List (List Nat) := decS stop_W 32 [0x2417309024191d7,0x9302453d18c9d0d3,0x73090489104d7c99,0x70d2547e93090218,0x4173024146d62a30,0x5891f96c9993072d,0x1f3d730970391630,0x3097039417309702,0x7028917630242987,0x9730970248918309,0x3702119760241cb4,0xb025173025186976,0x986373b025418373,0x73025151d8763022,0x241d9497302517b8,0xfa763050d4891760,0x3097210a663041cb,0x254151d763039416,0x12d73039541f9730,0x2541cad72a02541,3]
set_option maxHeartbeats 0 in
theorem stop_I7x7 : LevelN true stop_T 7 stop_D7x7 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 520 [0x7d289200f202200f,0x4900949094909205,0xd49094909490300f,0x53e490949093eea1,0x1892a19e0f6a3eaa,0xfd010400f12a12a0,0x2046d0202c7d46d4,0x92702727272725d,0x9b909b909c93c93,0xae0f4904904909b9,0x905ee4904904ee49,0x9c3e490aa73e4904,0xee00d0101991991b,0xd7d09a600f500f0d,0xdb3d09aaae019b9a,0x90ba9bba0bae7dc3,0x907ee1c5d9b060e8,0x95d189ba189be0f8,0x7fe00d0189189089,0xe7db3d891891899a,0xf99d890899b891,0x890899bbae9194d7,0x7948ed479ef5d0ad,0x495eda4ca6dd4b6d,0x58eda41987d26d79,0x9a6800fe6d5cd479,0xd19a70e3bd9a70e,0xd01f1d19a19a09ae,0x4df1d9ad0d170e5b,0x1a00f1900fea19a8,0xa1ea1a00feab00f3,0x2062d31eac00f49e,0xf62d02026b2a97c,0x4e20a9280ea2d0d0,0xe21b20250d2081da,0x29c4d250d0250dbb,0xfe00f01de0fce0f,0xe0f0141694010ff0,0xd14210f110f1429e,0xdcac6d87d26d79b0,0x97919794ceda791b,0xfcab0d100f310f1,0xca90e19fe0fda441,0xa193cdca19791979,0x16ca610f510f15dd,0x90818199816de298,0x9ee9e29029081812,0x815180f0f129051f,0xf0c1f0faee012901,0x7d910fb8e810f710,0xa1eaaa710f0caa3f,0xa0eaad2d08d2ee1e,0xe04b0e40ed2d0cd,0xe48a04c0e8a4104c,0xd7d12f0fb5e160d0,0x10d798a10d8a10d0,0x5a8a579579518d79,0xa5aa9e328dc905ad,0x819981298018129b,0x70bae0e107697070,0x2017071760d00e70,0x727202023f0f2020,2565920]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x8 : List (List Nat) := decS stop_W 32 [0xd0241663024146d7,0xd41760b1d2416655,0x6302456d176302da,0x1a463025da44a498,0x17c9302489176302,0x5a097216630263d4,0x51f986372510a873,0x418737051f969730,0x1635a09724176372,0x93090241886e9024,0x4180d76302180d6e,0x497630241ab76302,0x241191b76027a41,0x8917c93024111d73,0x630ead24173025a9,0x1d9fa863033d2417,0xb737039518763024,0x251a40c737039514,0x8782d37902541830,0x6c30251]
set_option maxHeartbeats 0 in
theorem stop_I7x8 : LevelN true stop_T 7 stop_D7x8 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 498 [0x2b93092323232323,0xa14f0fb923232323,0xdd1a10f09b913490,0xbb10f1090fd13239,0x60c90c905f0f09d,0xc94041ed404c90c9,0xd4cadc9c10f0c940,0x9488e296d10f29bc,0x192ed44bd6bd1931,0x94e10f19319320d4,0x19320d413df10f41,0xd20d19c9d13d198a,0xf30d6c13d020f338,0x48d120f38d30d120,0xd56d030d58d030d0,0x30de2d030d048d30,0x6f0f3c9348d048d0,0xc93c918e220f3c93,0x9c00f32b30fd3c93,0xe0d10f0e1320f13c,0x32d1290181818010,0x1abeeb1802901816,0x5078d68d01eb10eb,0x5cfd078d068d5050,0x4795454545405450,0x10101e0161320f65,0x7d79e1d01420fd0d,0x79011e790e1d55d3,0x79079078e04e22de,0x20fc2d2020790790,0x7d0646d5dd2b22b5,0x93c96009f6d0262c,0x93c9609b9609600,0x94609b93c9609b96,0x9401c41c407f0f4b,0x20fb9dfe1c4620fb,0xa20f1c920f820f47,0xd18f0fea1b20fb94,0xc20feab20fb9aa88,0xaa1ea140eaa1920f,0xfd9f0f30323d20f3,0x3a9e20f303dbbfda,0x321e81dd20f3af0f,0x49030f094909f20f,0x94909c2d4909490,0x130f7b4909490949,0x7b17b1130f34e7b,0x3fa8a3bf0f3017b,0xc301c3dde303036a,0x1e63fac93230f031,0xf751d7f0d330f73,0x98de7db3d51d7043,0x764d69004dd5d507,0x5cf0f99d75757575,0x93919c0d39195757,0xf193919530fdf0f1,0x490304b730f0630,0x20edd239239]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x9 : List (List Nat) := decS stop_W 32 [0x89149763024190d7,0x44d31c0254186024,0x23917c930241cb7,0x7309702394183097,0x43a14973025122d8,0x241763001d216602,0x63054d241763001d,0xbea16302e1d41197,0x163025bea4173025,0x26aa94173026aa9,0x21d417370221d163,0x62a30221d4173702,0x97021cb75c0541fa,0x41f96370200d1630,0x98370200d4173090,0x7058917302542984,0x1659370548918593,0x637025296305ea89,0xd09024165c090241,0x63070d24664]
set_option maxHeartbeats 0 in
theorem stop_I7x9 : LevelN true stop_T 7 stop_D7x9 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 396 [0x3c93c93c93c93c93,0x830fef0f32b303c9,0xfa30f3930fc93cce,0x1fbeea141e3c9b30,0xec9dea41eea6c23d,0x30f49ea3ad1ea141,0x9049030f8e31ea1b,0x947d0c90c90c30fc,0xc90c90c90c9c30fc,0x19a00d3fe9a00d9a,0xa19ad7df0e09ae0d,0xa129afe01e919a19,0x94d01e1d0de99a19,0x30f01706917171e9,0xfa8ee30fff0f22dd,0xd30f22daa4a8df30,0xdb5d040f1ea1eaaa,0x61ed2d7cd51eaad2,0x5c9530b900907fd,0x5c9530b95b9509b9,0xb9095c95309b95b9,0xa50a50a50a50a50a,0xb95140f71ec20f50,0xf2001f340f240f2,0x1092101f21232344,0x977d67d10910977d,0x910914e10967d10,0x1f109540f6ae1091,0x391390139f7e0120,0x4903903918010391,0x181018181490490,0x995d189189301f89,0xe01b2d1018918908,0x1b2d010191e79d81,0xe0e61d01079d161d,0xf42926e47be061d1,0xf0995cdf3d296640,0xf0427d010990401,0x40f994a317d69874,0x8d6999b8d9969998,0x19bc7a1e0c8d65db,0x9c6da3da1e197b1e,0xe940f19719330f71,0x12a129a40f7a19a1,0xe910b12a1b40f010,0xb9010b10b1501f49,0xb9090b903c979090]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x10 : List (List Nat) := decS stop_W 32 [0x4176d7305a9166d6,0x9737025151d73025,0x5ea1f963703951f,0x21cb7ca302542973,0x9730241cb9a76370,0x37021d9730241cb1,0x518c1d763041f966,0x17309001d2165930,0xfad2417309001d24,0x7309024152d73090,0x54c0d1730241d919,0x9173054174d65930,0x8637027a17637023,0x239418993725418,0x187637027a418637,0x302fc414b7302fc4,0x6d2416309070d246,0x1a473f1d02546308,0x25152d873a0d025,0x3027a411973]
set_option maxHeartbeats 0 in
theorem stop_I7x10 : LevelN true stop_T 7 stop_D7x10 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 442 [0x1601f0101691691,0x2908199129900f01,0xba81e1c1e0819901,0x801c1effd99c1e01,0xec40f40101691690,0x4d8dd40f701f47b1,0x97a4e40f74d8d9ce,0x5d06a06af40f6a42,0xf220f26a9fd06aa,0xfcb0106a06a06af4,0x3031cb0cb1cb1801,0x50f0303050f3b00f,0x4d503050f0250f31,0xa95069d59d53a051,0x9a910e5ed514da95,0xa9e5e52dda9a0e5f,0xd1d5350f0fad0a95,0x1717170785d17105,0xa2901012a129dad0,0x989e98901012a012,0x89e989e9171ee91e,0x91891901f89171e1,0xa343030108918908,0xafd3fa3450f30c3f,0x31cd2dd450f30bfd,0xf39ead010717b0e,0xc0ed1e550f39855,0x3a10d4fe3a10d3a,0x3a0a01f23a3be03a,0xe07903a03a5a0dd0,0x650f03ab01f3a1e1,0xa06b03a0c01f6a3a,0x9750f07903a3ed03,0xfe6cc0450a90f2ea,0x96be079503a033db,0x20f53aadd054dd07,0x5790850f10ea9796,0xf5e6ed07906bd01f,0x96061612ae2963a9,0x5252520106691612,0x1012912a12525252,0x1f0093230090129,0xa10f091098be109e,0xffb950fabfb97e39,0x11ffbe10ff01fa50,0x7211ff1e4fb111f0,0xfb50f01717170171,0x3b50f3b930303c50,0xb302e030a20f140f,11128893]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x11 : List (List Nat) := decS stop_W 32 [0x910a73020bd41197,0x69767c0241637058,0x902429873097021,0x6a41873025b41873,0xb7630243a10c8302,0x43a11bd83025b414,0xd73024119eb76302,0x248919a730254103,0x5187302489119730,0x37000d41f977c302,0x2411987309022986,0x149730243a119730,0x7309021a46602a94,0x7024891863702891,0xd5d73054891bc763,0x3025496d63054891,0x9724187372c02517,0x43a18637023a1730,0x18636b0241763702,0x372c0254]
set_option maxHeartbeats 0 in
theorem stop_I7x11 : LevelN true stop_T 7 stop_D7x11 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 519 [0x11f3d50f3b923232,0x30511f411f3d50f3,0x99080990611f0312,0xfd6a0d0e8a711f80,0x496a36a490bbd799,0xf347d49304908a6a,0x202ffe22b498a250,0x95966d202e8d60e0,0xdd59d9dae5de9592,0xad916d93de959195,0xfe6d6194cd59d9d,0xe91e91bee29e9e5,0x290e932d1e9129e9,0xd129092d1cee640f,0x40d240d3a9091d92,0x3d363a9240d240d2,0x3d22e12e323811f4,0x3d3f9240f343d034,0xf50f303d2cd43d34,0xf25252525205252,0x260fcb160fcb0106,0xb0cb360f1cb1160f,0xf332e36c3031cb1c,0x30ebe3030332e020,0x8bbd2911f828bad0,0x161d1b2de0e61d12,0x953d59061d010f9d,0x19d9daa3d16d93de,0xf19e919e919e94fd,0x5953d1959560f460,0xe91959660f19d9da,0xd915dda19619e919,0xe800f2c32319760f,0x3d520f0de72d0bc,0x2d02c0860ff921e2,0x35303960f9cd82d7,0x12e3fa3960f363fa,0xfd61ebed1dd3022e,0x60f1c1d12dc1d097,0xae810f49e30f109a,0xde10c4922db60f17,0x93bd5bd199a19598,0xd19d920d591942e5,0xf199a195919598d,0xf19d920d591959a5,0x9199a199a1959c60,0x60fd938d20d196cd,0x33d4bd3a33d3a192,0x830f23addd03a03a,0x6bd152e0427d03a0,0x17d03a43acdd033d,0x8b06908b0a11f9ad,0x1694b1b11f23d010,0xfdbd0139139014b0,0x5a1ece5a1d11fc11,0x4a595a62e15a15a1,0x8959895989598959,0x8959895989598959,0x923a13ae11f42dcc,0xd07ed60f563d27ca,0xdda951e63d663d4e,0x3d5a9d5ee60f63d1,0x35c5e350f3562a96,0x3a93a93a93d9d54e,0xf11f32b303a9f60f,0x135fce62e1740f29]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x12 : List (List Nat) := decS stop_W 32 [0x24111d73054126d6,0x4185960241873090,0x2180d62a30902c5d,0x7309024180d73090,0x442d1730902412bd,0xd6632b0241730902,0x3097924163054166,0xbfa7309050d48917,0x6c9370216309041c,0x37021f3d76370391,0x7024173090394166,0x3a18637039417c93,0x6384d0216632b024,0x5b0b166384d02417,0x1a473026a4a16302,0x5ea8910a710d3025,0x21863097243c1730,0x8759302529873097,0x302fc18699302529,0x2a0902414b7]
set_option maxHeartbeats 0 in
theorem stop_I7x12 : LevelN true stop_T 7 stop_D7x12 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 474 [0x70f5920169101691,0xed0a25920592290,0x20a10a10a8a0a73d,0x7d0a170f10a10a3,0x10afbd20a31d10a1,0x291012949010a10a,0x106129606129601,0x1591590259159159,0x5915929270f5911c,0xed9ed6a96021f010,0x370fdeda971d1a9a,0x1f18a1121f8a470f,0xf71d671d570f022,0x21f71d22e12ea904,0xa971d421fa971d13,0xdf1d2ae7e0101691,0x8fdf1d183d1e0dd0,0xf017bd400f75d2a0,0xf158d83d670f730,0xa010159d1e159036,0x9770f0101591d1e2,0x66d0a98c0a9c5d0a,0x870f0eee10da90a9,0x521f9b3acae5a03a,0xb072e5a97d18d98d,0x82e5a8eed00fc5d9,0x70f6aba5a6a9b64e,0xf06aa5d06a5a06a9,0x6a970f621f26aa70,0xd2a00d106a06a0,0x9e989c3de900d02a,0xba2a89e989089e98,0x9770f089e128dc90,0x928df5d0a98ccc0a,0xa9a1db7d0a9cc0a,0xd505053a8fe10da9,0x5be059bd60f97d98,0x55a99ef5d92e5795,0xed23a9ba59b531ad,0x93a922d721f3a96d,0x91095253821f00,0x915253096505253,0x10918ae0910915ae,0xfc60f950fa7e409,0xffb4b70ff10f4b7,0x91840f14abf1e4c7,0x19901b8d77d1819,0xc01891aad8913c59,0x891e93ce91e916d3,0xe7de93c0c7de91e9,0x9891e91e9f8d1e91,0x2d18cfc1e8d8901e,0x990e19d919719705,0x1d5fd1936d2919d,0x94a2ee70fd70f194,0x2919619615d19da1,0x25920129106911ce,601]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x13 : List (List Nat) := decS stop_W 32 [0x4298830251a43bd7,0x7024119496993025,0x37025179930251a4,0x25176c370254186c,0x7c30902417370f5d,0x3725187593725187,0x2541763021198799,0x4bd3090241799e90,0x2592d4760e2d2416,0x7993025461d75930,0x3025417993792541,0x4177c30541fa782d,0x93702518844d3025,0x542979930395417e,0x6373d02541738a02,0xbd025417302a6d41,0x54176307a410a735,0x93013d541736bd02,0x7252986670214969,0x302189a63]
set_option maxHeartbeats 0 in
theorem stop_I7x13 : LevelN true stop_T 7 stop_D7x13 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 397 [0x39193919921f3919,0x193919b21fa21f19,0xa197dd2919391939,0xe6d19401d36d1947,0x9109d21fc21f096,0xd109aa1f20f2f50f,0xc70f1941a19efd9c,0x6c38d1920d194f1e,0xdd2e21f239196c19,0xdd01b2020239099d,0x916901f21f020acc,0x202a031f0269016,0xe07131d0170747d2,0x909d0f70f36d0562,0x6068c0fc0f70f066,0xf4cf9066976dd5d0,0xce203d02a2d2c510,0x2dfd02c029c202c7,0x2020c2d20219d2f9,0x91fa49689491131f,0xf30f1231f1fa4914,0x3ab31b91910f331f,0x80f3ab3ab3ab3ab,0x20920920923ab3ab,0x431f00920926030f,0x9bd04b58d083d040,0x90531f49404b180f,0x4631f04490ac4904,0x20202731f0280d0e,0x35d6c7d020b2e06d,0xbe4b024069409d08,0xba0ba28d0c908501,0xa7c40f7a77a704b0,0x8ce50e280f297a77,0x3931f7a47831f7a7,0x31f3131170f31317,0xf042fa40405253a,0x380f2fa88d2b9238,0x31f2b920e2720fb9,0x202020690101691b,0x129d0202b9300f20,0xe129d16b111ee00f,0x903e294e80e70d72,0xa4d4e887d6839bc3,0x2d1760f39d0123e7,1285381]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x14 : List (List Nat) := decS stop_W 32 [0x25a9ba1759602186,0x10a7593058918730,0x4667021696630489,0x863025da4630258c,0x8632541dc6379251,0x6302594d86303951,0x63026a1863025b18,0x30251a86302517bd,0x1d18637025891698,0xa8309701f963023,0x3954149837039541,0x18630541f9697370,0x6302561d86b6d025,0x902184b73a1d2518,0xb40b1760241bc630,0x173026a44a173025,0x7790254183779025,0x2541737905410a73,628416]
set_option maxHeartbeats 0 in
theorem stop_I7x14 : LevelN true stop_T 7 stop_D7x14 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 331 [0x7931ddad190e480f,0xdd1480f580f15ce2,0x5cc31f7b5c7b19cb,0xd1414017b07b17b1,0x680f14107d41485,0xf8a23d0c8d6a08a,0x5025b10930f8a068,0x1e025b6b26b20202,0xd02750fcfd0582ee,0xe9ee66d2e3dc4d49,0x682fd3913e5c4eb4,0x83fd3909867e780f,0xea0d39ca8ca880f6,0xf085db1da0df4d56,0xd31f08639980f630,0x751d87ed6839e31f,0x999390718dc3d51d,0x291948e6ea80f683,0xe2901291032d17de,0x960901291091d10a,0x1fa0d39c0d390960,0x80194a0d2ed42ef3,0x3903952e025bc7e0,0xe8690f8d191e1ba0,0x9e858194d818bac9,0x4a92e04d210fbad,0x5068d505078d068d,0x390390390bd078d0,0x39ca8cab80f68cbd,0xd205920592bb8bb6,0xb1091259259259d4,0x1f7d49a8d23d1092,0xe909bdee909e988d,0xd10f09e91e909e91,0x41f991091091cde,0x391991991990e0d1,0x1b4aac69d0d4a1b0,0xb1d0241f0ac0141f,0x202341f20ac075d1,33686893]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x15 : List (List Nat) := decS stop_W 32 [0xc025173090289187,0x6983779039517371,0x7024169737023951,0x4188377903954186,0x92410c8799e9025,0xa10a863024119883,0x35a0241d98630243,0x2516302434d11976,0x9737000d1f965c70,0x5c70254176702414,0xa0254173024189a7,0x1638bd02414b75c2,0x309bd2416305a9ba,0x70251735a7039517,0x635a70395418c6d3,0x3090241730902429,0x5416602a9149664d,0x17370251dc75c5a0,0x937025418e937025,0xd0d30902417e]
set_option maxHeartbeats 0 in
theorem stop_I7x15 : LevelN true stop_T 7 stop_D7x15 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 448 [0x5953d42e59159159,0x8e0101059e4d1591,0x91691690e8e95d1d,0x80f7fee99c80f016,0x70f600f500f441fc,0xf2be799dae07078,0x6fe507541fecd0d8,0x5b51055b502e1e5b,0xfe3d49d5050552e,0xd0bd501adadd52e6,0x9fe5205eb9eb7db4,0x4019d7dd8700f4a8,0x62916aad16f6d09d,0x32eace323012913c,0xeda2d064c2632302,0x3641f2f98cd1cd2b,0xb93f2da8d36e80f,0x6e3fed741f13470f,0xf26e20f2f80f2fab,0x2912841f23032f80,0x1b2d81e101819901,0x111e110f129df9d0,0x251e70d21d129d6b,0x3dd21d5ad92e1a0e,0x9981829808d2f60f,0xf39d01080801080,0xd139d042d1090fe5,0x2027272727052d42,0x1f5c252525252525,0xa7ba41f4a80d4a94,0x80d5a8695a80d5a4,0x9190f0101595a57e,0x1990f0e1190f5fe9,0x5252099199080199,0xfe525252525a70f2,0x3d5984a01e694a8c,0x9280f19e91959195,0x9d40f19d9da59195,0xda3de5de91959195,0x96ad19d9da591953,0x196d919e919e9195,0xf4919090fd9d6dda,0x496049014902ab40,0xb4904902a491089,0xa60f112d09149010,0xc41f49b41f24e109,0x94a84a09b9099de1,0xfd03911fd4a094a0,0x2b2e03914de69011,0x20692b2e430f055d,0x424240837d020420,0x2022a2026ee]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x16 : List (List Nat) := decS stop_W 32 [0x2542975930254297,0xa16309020b169930,0xabd3025417309024,0x1c02417637902417,0x91d7370395169763,0x2a30970217370251,0x2d18730970241698,0x63d6d0241730902f,0xb0241763086d2417,0xa75930904891763b,0x395149737039510,0x3a18373d02518737,0x548910a8635a024,0x2541730214d51637,0x630241d90a830bbd,0x1cb87305e6d410a7,0x9763702418830902,0x26a41cb73054ba14,0x2ea4176302ea1630,0x6302e1d417630]
set_option maxHeartbeats 0 in
theorem stop_I7x16 : LevelN true stop_T 7 stop_D7x16 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 410 [0x90ed19d919719719,0x1947a19e40f2919d,0x6196d6d19da1947a,0x901074d1290f2919,0x25252520101390f2,0x8af4d0408ed02525,0x58d83d3ad08a8bd0,0xf10383d345e490f0,0xf306aa5d06a0d41,0x103fa355e590f015,0xd2fe57505754d44d,0xfae082e554d60e44,0x6d020286dfcd64d5,0x2692690296d57d28,0x57d2890890e41f20,0xd020ad02e8d02020,0x1040d140d140db7,0xe03c2e36530f41f3,0x232323232323635d,0xf051fb9020922b23,0xec2e5656650f0850,0xc2e0b9690f0b90ef,0x2a1151f1b901002e,0x2d018912a02a7bd1,0x1ba29e1251f12a1e,0x1990d7d199018199,0x51f0ba39e104ad08,0xad1fe010ff00f083,0x1704dd80f72e0104,0x1370f717580f0170,0x869a6e3eed451f13,0x4181801018184d80,0x87e53551f2424240,0x651f20eb903faf7d,0x9790fe91e90e3e80,0x3db6d01790f0e91e,0x2dcc21d507937d03,0x805c08b05cb4d07,0x60f0108b0b9540f1,0xc90c91c91751fc9b,0x51f46ec8d0091c91,0xfc8d050910095258,0x5253060f50525e80,0x2020232525440f10,2904309]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x17 : List (List Nat) := decS stop_W 32 [0x10a82a30548910a8,0xa0252987305ea489,0x1d976302a6d41738,0x63024122d7596024,0x2516596024152d7,0x16302fc489173cbd,0x596041fa65960489,0x5416973097041f97,0x7309021811d79902,0x240b172a302dbd41,0x973090244a173090,0x3025298760241194,0x1863090218c1d7ca,0x9024c0d173032d2,0x1ec6309024ebd173,0x859604175d659604,0xa489172a37902541,0xbd63725195d63026,0x6335d2518630241f,0x37395186b6d02541]
set_option maxHeartbeats 0 in
theorem stop_I7x17 : LevelN true stop_T 7 stop_D7x17 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 392 [0xc7bc70b8d67d8069,0x60f460f50e7890fb,0xf4a51f951f7310f5,0x232b51fa2e1aed70,0x90f3232323232323,0xf310ee3b93130b39,0xd0bfbd5ed31e3990,0x530cf7d30b30e3fe,0x310a90f3fa50a90f,0x3131313b9313c51f,0x916910910913131,0x159159d51f530f59,0xa73d8a73d0159059,0x1e51fa30f8bd8a18,0x13c94107d427d17d,0x3d19ddbad3e2dc93,0xde230f18a18a18a2,0x9131e061f41f51fe,0x90f8d189191e12a8,0xd2020202020ce018,0xd4d20229b80f59a1,0x4940404259259259,0x16129780f6296404,0xf6296010674d1606,0x2d20106106129880,0x8d2b5d09db2109f,0xdfd8cd80e3dd0921,0xfb1e4aa21b0e261e,0x660f000f890f4161,0x70f74d8d410f4d8d,0x9a80f591429a2e4e,0x159059e4d1591592,0x1291818010159159,0x90591420f1591590,0x15929261f5901015,0xb91b90105916b159,0xc10f13c90a1361f1,0x1b13f2d31461f1b9,0x90fc904940698fd0,0x5e1c91b90f44ec9b,0x1691c91c91c90c93,0x9016016916901069,0x97d51d751d703903,6911639]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x18 : List (List Nat) := decS stop_W 32 [0x302518737051f987,0x1b737051f94b7d0d,0x99e9025187630241,0x25461d630211986,0x254183025410cd73,0xc959024162a31cd0,0x9607a4165c602416,0x92d462cd5c024165,0xcc8302513cd63025,0x9241f4d637902541,0x41d83001d51fa630,0x2414cd631c02541,0x5187370254151d83,0x7302415cd6f6d302,0x2442d175960243a1,0x63024119a4d75960,0x257cd16302416cd,0x891f9730258cd163,0xfa630221d1863705,50793812]
set_option maxHeartbeats 0 in
theorem stop_I7x18 : LevelN true stop_T 7 stop_D7x18 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 335 [0xeb1801940f9beeb1,0x9c90f01d024df8d1,0xf02028202c90f026,0x90f50505d1d51d90,0xf938a30353d3d50d,0xd3a934cd3d3032b3,0x209d19d5fd3a908,0xe03d202025d219d2,0xc47e82d0610f2c21,0xefd02c0860f0f902,0xca8ca070f68cbd39,0x1f02402727272727,0xb10b10be2d10b56,0xb90b90934930b909,0xed6ed1820fb9661f,0x317930e0b1bdd793,0xd0b1f2db91690fb9,0x9009b988db10f1a9,0x39b90b900934930b,0x13d813d270f6838e,0xf08b08b009609609,0x80f8b490f670f980,0x181801015910491,0x1601049590f09e01,0x27274a84a84a9980,0x90a01761f0127dbe,0xa30a1570f0a10ab,0xf0aa8d30beed34ed,0xa10a73d0a73d080,0x2e310a10a10a10a3,0xb302e0961f861f3d,0x3b9303340fd2e03d,0x1091091d6e0d2e30,0x9609609609109169,0x9960d099099060d0,0x139069010160db7e,0x1818180139]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x19 : List (List Nat) := decS stop_W 7 [0x70d25863029cd186,0x5186986370218730,0xb6302596d863702,0x3025da4a630258c]
set_option maxHeartbeats 0 in
theorem stop_I7x19 : LevelN true stop_T 7 stop_D7x19 := levelStep_fast (nl := 626) (nx := stop_X6) (decH stop_P7 78 [0xc290181810390606,0x7c55d35d0c6d26dd,0xb18d98d0dc0fddfc,0x82da2d08cfc70d0b,0x604cfcd9dc4d49d,0x9de8d025ba40f01b,0x3902576d064d49d8,0xe290f682fd390390,0x390f683fd390982c,829642]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7 : List (List Nat) := ((((stop_D7x0 ++ stop_D7x1) ++ (stop_D7x2 ++ (stop_D7x3 ++ stop_D7x4))) ++ ((stop_D7x5 ++ stop_D7x6) ++ (stop_D7x7 ++ (stop_D7x8 ++ stop_D7x9)))) ++ (((stop_D7x10 ++ stop_D7x11) ++ (stop_D7x12 ++ (stop_D7x13 ++ stop_D7x14))) ++ ((stop_D7x15 ++ stop_D7x16) ++ (stop_D7x17 ++ (stop_D7x18 ++ stop_D7x19)))))
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x0 stop_I7x1) (LevelN_append stop_I7x2 (LevelN_append stop_I7x3 stop_I7x4))) (LevelN_append (LevelN_append stop_I7x5 stop_I7x6) (LevelN_append stop_I7x7 (LevelN_append stop_I7x8 stop_I7x9)))) (LevelN_append (LevelN_append (LevelN_append stop_I7x10 stop_I7x11) (LevelN_append stop_I7x12 (LevelN_append stop_I7x13 stop_I7x14))) (LevelN_append (LevelN_append stop_I7x15 stop_I7x16) (LevelN_append stop_I7x17 (LevelN_append stop_I7x18 stop_I7x19)))))
def stop_X7 := toC16 stop_D7
set_option maxHeartbeats 0 in
theorem stop_N7 : 615 = stop_D7.length := by decide +kernel
def stop_P8 : List (List Nat) := [[0,1,7,4,11,13,2,12,5,14,3,20,40,41,15,17],[8,9,24,6,19,33,21,22,44,10,47,28,39,58,25,43],[69,88,89,67,75,65,53,37,38,127,18,29,32,35,63,62],[49,140,145,64,149,60,42,56,68,703,239,1232,78,732,118,85],[225,226,148,93,129,147,77,135,921,839,698,1265,866,1131,1132,122],[1079,1080,996,817,666,1193,924,763,1034,1070,139,655,1066,379,256,369],[46,404,490,1240,138,1128,51,709,978,793,908,1052,1056,811,707,812],[801,1030,1166,484,113,918,946,820,91,348,272,182,1040,227,824,764],[896,1211,313,1175,795,345,291,1091,850,1164,944,894,1149,1100,752,860],[677,865,1103,1142,892,1028,1008,1260,887,968,893,1029,1187,663,969,727],[1165,821,1228,1183,938,1112,1230,1136,740,1121,804,805,925,920,664,567],[1088,131,835,1199,693,528,963,981,809,803,729,807,1041,498,687,692],[856,1082,691,1126,696,1110,1133,1090,816,683,765,1176,808,202,1200,1064],[970,813,1106,1226,733,685,905,187,702,1065,659,922,263,168,796,1222],[903,1208,904,1209,781,971,1231,1266,556,314,1234,657,1050,1051,1192,1248],[472,141,1135,1105,193,1182,826,827,674,560,268,658,1119,1127,532,328],[426,23,178,1101,823,875,690,792,829,783,1114,308,879,425,295,909],[704,956,955,1129,1061,864,320,958,957,1130,1062,1247,828,883,715,1235],[318,819,701,434,1026,1161,738,874,1084,267,950,902,931,706,1216,1073],[831,962,1150,1147,878,972,1162,665,899,708,784,785,1081,1236,722,1075],[1118,723,1076,500,959,960,697,772,927,806,1141,992,283,645,888,1053],[760,1184,1174,632,631,889,1054,814,939,890,1057,768,1122,676,786,949],[304,254,762,258,794,734,770,1092,876,1220,711,775,942,834,790,1134],[777,1224,961,502,260,857,1013,967,862,529,837,891,800,926,810,667],[736,1143,1024,1207,940,183,699,750,999,1000,934,1225,672,678,730,825],[842,907,861,1012,694,1015,409,882,787,299,753,180,724,1049,1172,725],[1087,728,1173,684,1042,822,912,778,779,913,884,788,830,1152,457,1195],[867,838,947,994,1156,1138,870,840,948,997,1158,782,717,716,1214,1169],[444,719,718,1215,1170,880,933,200,1120,1010,858,1055,1210,965,1177,745],[1115,749,979,985,429,1223,615,917,1020,508,108,937,1036,1035,1014,1186],[1144,1254,1025,731,780,558,1233,751,974,952,951,929,928,1241,998,995],[873,1097,1242,1006,1204,464,1009,983,797,1069,374,984,1145,1190,1203,991],[1196,1197,1001,988,987,1044,1043,468,1078,982,1262,1264,993,1089,473,1021],[1111,296,851,774,1117,1261,1219,652,1027,82,1019,509,1159,1167,1168,212],[849,895,859,1107,906,714,766,746,1139,798,496,1074,1031,1255,923,720],[282,660,459,848,1205,1123,1218,986,818,712,747,748,686,1212,1011,1151],[1005,1072,306,252,1046,990,156,742,1188,575,743,1178,342,1023,1102,503],[298,288,70,705,360,1067,1068,319,523,900,1083,602,516,344,852,670],[1243,540,494,758,741,841,799,270,1077,315,517,868,1137,759,1157,871],[1140,767,737,1033,1038,735,420,832,916,833,603,680,452,744,815,773],[1213,688,843,791,450,1163,910,668,1221,515,310,376,941,1246,679,550],[945,1249,681,184,340,1003,755,1116,325,1238,1191,513,455,976,977,869],[761,1251,872,769,405,440,847,881,855,886,661,662,901,771,754,757],[436,423,48,914,915,943,553,936,836,1153,431,1058,1047,1016,911,885],[368,953,930,1181,1171,507,935,919,710,863,845,669,695,1018,1104,1154],[975,1048,964,133,415,989,1045,1160,973,546,1206,1245,671,338,525,1032],[1229,1189,1155,1093,980,673,656,633,675,1037,103,1268,854,1269,524,1039],[1085,1086,1148,561,1180,1002,1198,721,294,522,726,1227,1113,700,789,898],[1125,1108,776,1109,316,1267,1263,1124,1094,756,1194,416,443,341,501,526],[682,343,392,1179,1060,1059,802,713,689,897,471,290,1239,511,580,1252],[1098,1099,301,844,1202,1095,495,279,1253,277,1004,1071,1063,454,1250,1237],[285,1096,398,266,853,846,1244,739,576,966,1185,1017,954,932,1146,1256],[1007,356,1257,1258,1259,337,1022,1201,877,1217]]
def stop_D8x0 : List (List Nat) := decS stop_W 32 [0x4138d79959025417,0xa873025416973025,0x30254191d7302510,0x112d7309024148d7,0x73025b410a730254,0x6a4149730254158d,0x187302541f4d7302,0x3068d25417e93025,0x8d2541735a025187,0x72a3005d25418307,0x2414963015d2541,0x54c0d185c0254166,0x7302588d41735a02,0x76302186630243c1,0x25891730902410c,0x1fa7370254891837,0x83702541fa837025,0x25414b8e93025418,0x75935a054173a1d0,0x325d02541]
set_option maxHeartbeats 0 in
theorem stop_I8x0 : LevelN true stop_T 8 stop_D8x0 := levelStep_fast (nl := 615) (nx := stop_X7) (decH stop_P8 643 [0x59a1d01053d1e00f,0x3f00f3030303030,0x790590abb0399c03,0xdbb9c239b90a3959,0x39073d63d39020bb,0x3d0dbd39cbdbb392,0xfbd89ebd010f1398,0x1da1cd1890fc0cd1,0x993d0492cd018910,0x93d2cd4925960591,0x2049b3da3d202019,0xcd1490493cd93d49,0x14cdc3d110f10914,0xcd01091c3d6c3d09,0x3d5cd0d3d020b905,0x8cd47cd0d3d6cd0d,0xd141291bcdacd9cd,0x121b91dcd1414cc,0xd0ddfcdecd401dcd,0x1a0c4141414d911d,0x210f0d9100910ac0,0xc3ddb1d02dd10b91,0x4934904df3de3d31,0xc5dd494dd1cb1d1c,0x96dd030349349031,0xa11a1310f3492c64,0x109101b91591b911,0xd9dd18dd7dd01d9,0x10f017dd1010d130,0x1921901012131214,0x95b510f619261949,0x1891926194919061,0x1b915a1b911a11a,0xdbdd1add01d91091,0x5ac1dfddedddddcd,0xdadd0ed0cd1d0ed1,0xd54d44d34d24d114,0xd3ed12edd1d1ed64,0xed5ed0cd1d4ed1d1,0xd58ed29452957ed6,0x945610f4bedaed9e,0x5154ded710fced2,0x20810f74d010502,0x102059106a06a03c,0x90cb0910f0d91009,0xd6884db10fa10f00,0x1fd00fdfedcb80ee,0x10f5dd49ca30d20d,0xd4994d0cbd10ffac,0x1dfa064d490fa02f,0xca891da494fd3fde,0x10a4d18901e10f1,0x93a991a5fd991a99,0xd3a9906fd99040d9,0xf4de4dd4d99c4db4,0xfd31a37fd20b905d,0x9fd050d33a3031a8,0x5d23232323232303,0x5d45d235d325d3a1,0xabfd1afd1bbd2035,0x65d01afd10f10f13,0xcfd803a701b90159,0x807070870dfd203a,0x19b1defd19070320,0xde3d381901975d38,0xd193193193190f3,0xe198ffd0193196,0x79619021910e3198,0x9606767967960796,0x6796796396767967,0x5a85d01020e1020f,0x14a012130e120]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x1 : List (List Nat) := decS stop_W 32 [0x251ec7335d025417,0x1f3d737039516370,0x73702541ec837025,0xa025418837039541,0x51735a025414b835,0x8993702517593702,0x7025418593702541,0x172a302541ec8993,0x5410aec735a09024,0x498302540b10a830,0xc3025417302544a1,0x1fa82a3025489186,0x5410afa72a30254,0x251798d30254173,0x83025418498d0d37,0x51cb72a30254145d,0x10c8630241873702,0x25410c883025489,0x14983025410c4b83,0x370253c173025489]
set_option maxHeartbeats 0 in
theorem stop_I8x1 : LevelN true stop_T 8 stop_D8x1 := levelStep_fast (nl := 615) (nx := stop_X7) (decH stop_P8 757 [0x4a14a95d1b91120f,0x14a01d9109101b91,0x40e10199199140e0,0xb220fbc013019901,0xa5d320f9960e50e3,0x99420fdb4a02df1d,0xe70ed5dc5db5ddb,0x23b2b0e2a0e90e28,0xea0e0520ff5de5d,0x203202020d0ec0eb,0x505050509950995,0x20fbc20505010515,0x5de0e65d29923b26,0xe01e3bf0e2dbd5db,0x4a12d206d720f311,0x21edb32db3820fdb,0x5130e51e541e231e,0x1515055915151559,0xe5010561e151500d,0x50505920f0505071,0x116d01081e1071e0,0xb02a20f70d091e,0xb22d00b00b0a1e,0x81e4c02b1e80d70e,0x1e0370d0305d55d1,0x59d1e126d010202c,0xe0202c20fb20f030,0xb920280d90d00ba1,0xe00b32d00b00b4c0,0x283df1e90de1e21,0x5050505050b90b92,0x1d20f501b11b1050,0x101012e02e46d36d,0x31234294692922e0,0x4e20f3418acd142d,0xd414156d31415931,0x480dd162d52d4252,0x414141030ff20f41,0x9fd05966d130fddd,0x8ab98a032eb96fd,0x5966d52e8a42e66d,0xfa9076d0a062e8a,0x1986d72e19598a23,0x2319019082e3195b,0xa6d3192195b96d19,0xb92e819219219319,0x190190198a190195,0x5904a01901921908,0x330f01a2e020a2e0,0x80090090805a0808,0x39c2eccb2ecc0d90,0x430f29923920cc2,0xb3da3d2392c530f2,0x89039630f0239239,0xe8908d2e1080b6d2,0xa0d1890a0d1f2ee2,0x30f0a1954d010b0d,0x190193190195b197,0x2190192190192190,0x5de5d21a2c6d203e,0x3ec6d013e23c20f,0x3202020e6dd6dc6d,0x9e90e933e23ecb20,0xcad0dc0df9e90e9f,0xffaf6de943e00e49,0x9007de9cb930f830,0xd20dd0dc0d017de,0x63efa53ee94927d3,0xe90e94937d0e973e,0xe83e72dfa054d490,0x1a71dfd717184993,0xb3e7012121eba3e1,0x801717071717c3e,0x8890808e3e898d3e,0x208088980f3e806b,0x7967639608a4d080,0x6804e6397676796,0xa30fba047d067676,0x24e10b9014e20ba0,0xba47dba82d0ba0eb,0x44e0ba1ba047d34e,0x4e10b30f14d010ba,0xe0e0164ec30f03a5,185]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x2 : List (List Nat) := decS stop_W 32 [0x410a882a30254188,0x73025410a4b83025,0x25417309024104d,0x417e93025417a8d3,0x3790254173a1d025,0x25418831c025417,0x241737025414b837,0x5a060d54172a3090,0x2541755d30254173,0x730b1d2541765d30,0x60d54183b8d02541,0x730548910a72a302,0xd251730541faf0d,0x7302541cb4983705,0x239517370260d51,0x418370260d541837,0x902410a73702395,0x14973090241f0d73,0x30902419a7309024,0x970216c999302417,48]
set_option maxHeartbeats 0 in
theorem stop_I8x2 : LevelN true stop_T 8 stop_D8x2 := levelStep_fast (nl := 615) (nx := stop_X7) (decH stop_P8 813 [0x192381986d74e19,0x193192319219219,0x319219319219857d,0x31593194e89384e1,0x8a4e13167d389031,0x3fc13177d3189301,0x6565656065d30f60,0x65656568c4e6b4e5,0xe0f30fe30f1d4e15,0x8040f01010e4e1d4,0x80090090805a080,0x904d75d31cb1d0d9,0x9f4e1c4934934904,0x30349349031c43e4,0x140f34920a4987d0,0x390a7d97d339305e,0x303033915e05e390,0xb905925e240f3930,0xdb90c7db7d40d50d,0x590b982e040d1a50,0x7d5955e45e35e25e,0xf44e75e065ed7dd,0x40f540f440f76d34,0xd3f5de5d2059dc6,0x9032026a10d30201,0x740f05995e85edc5,0xaf7d7940f840fe7d,0x202387075d387071,0x8d23c0df0de0d827,0x9863d20a0d90d790,0x9879879879807987,0x9879879787987907,0x5e79379818d27987,0xb64b096da40f798a,0xa060a638d57d28d4,0x9b5e060a060601d7,0x92d6065b60c9606c,0x9616096167a3cd60,0x69429c5e401d7a60,0xded422e694294693,0x290203029b40f429,0xe5e010a14029d5e0,0xd94140940904b942,0x42f5e147bc40f404,0x14091e40f4b9d40f,0x594145a106e414d9,0x50290203029f40f4,0x65626e525686d16e,0x65a46e6565b36e65,0x606565050f656265,0x68d58d0150f5948d,0xccda2d56d32078d2,0xd5948d82de5e0590,0xa2dd7d590a2d048,0x3a6d077d3d4d35d,0xf30303098d88da2d,0x8d1201350f103250,0x450fba012021592a,0x66e10302056e0ba0,0xa0ba1ba056eba0dc,0x11a76e89124d010b,0xbd550f013a86e189,0x9bc013199139aede,0x6e96e3b99bc650f9,0x990750f99040d99a,0xe02df1d992a5db6e,0xd6e893c6e205db91,0x930b8d323138901a,0x50f0103ae6e10309,0xf503030399ed84e8,0x5251a525251a950,0x252525265d525995,0xf050d507ef6e3b5,0x2d25206d17e505a5,0x89127e20579d1e51,0x50f167e57e47e37e,0xd8dc8d88d18901b,0x90c90c90c9077e01,0x1d010a10c9077e0c,0xb7ea7e97e87e8901,0x101010890c50f10,0xb12b12b12b12b10c,0x4092b12b12b1e8d2,0xbe50fd7ec7e0d50f,0xb160f060f04f50f2,0xe7e0bf8d260f0c48,0xc0e50e96ed8d46d0,0xca31dfb21d01f7e,0xdea08ec2e0caeaca,1630498]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x3 : List (List Nat) := decS stop_W 32 [0x518f0d7309702417,0x1f96302518497302,0x9730250b10a73054,0x2541f9730254a14,0x2416302fc410c73,0x75d7630241ec7c93,0x7630248917630241,0x241fa7302541c8d,0x14b8302541d8d763,0x30243a173015d254,0x43c183702543c186,0xb7370251872a3025,0x2a30251873702514,0x27a417630260d417,0x41730254122d7630,0x630241cb763050d2,0x241d97302510c87,0x5ea4173025ea1663,0x3025e8d417302]
set_option maxHeartbeats 0 in
theorem stop_I8x3 : LevelN true stop_T 8 stop_D8x3 := levelStep_fast (nl := 615) (nx := stop_X7) (decH stop_P8 806 [0xd6d4b0b4d15de7e,0x131d21df0de0d09d,0x9d18d28d4b01eaca,0x1ec9f6ec8d36d01,0x148e38e0c94b028e,0xeaca0caf0dfbe0d0,0xa0cbd58e92d4b0ca,0x5050505068e132de,0xda78e189039360f0,0x10890b0d188e890,0xf4d45d98e204a64d,0x8d4a09b4a0460f9b,0x8e48e9ba5e2029d0,0x139dbcd13c42d40a,0x2d4141456d1560f4,0xf41449d1dd14b2d6,0xc204a0edd4141660,0x14a0d91009105903,0x59d2890102f4d45d,0xf012121891201d91,0xd32dd2d0c2d09760,0xa1d0097ae1d72d22,0x7a09ec090c7a097a,0xe029029029029009,0x860f02902905ad5,0xe02969d0a91b960f,0x2905ab60fa60f0b8,0x909009c8e0090b8e,0x90f9d8ee8ef9d8ef,0x9f952e8af9055ef,0xc4d25d079dc60ff9,0xf9a91b198a007d19,0x14d8af989d8a98d,0xf0eb8af8ea9c2d1b,0xd91009103c20d60,0x919e0f9009e02012,0x9d009ef60fe60f00,0x8908a9d029e19e89,0x2890d9100910b2d2,0x6767639796796760,0x68070f676763967,0xe90e9f9e909170f,0x9370f270f0e9f9e9,0x2d0941d0470ff6de,0xd59e53e49e39ee9e,0xd79e69ee9e2d0941,0xe091ed41d0989e41,0xa9e806b700941d99,0xd08070870d3e203a,0x6194919070320809,0x961949190195bb9e,0xc9db9d6b61961961,0x4de3d0993099351d,0x21d51d6b51d04c30,0xfc0300d03020d31d,0x29dd9d030c5db5d3,0x2c2f2db0d80d0f2d,0x993f9dc9e073de9d,0x9d23904c33909930,0xe303919df9dc9ef,0xe9e60d393d9e030f,0x3d60d03d0492303d,0xc20303003d4938d0,0xae40cbf9e434902,0xbe902903ae2ae1ae,0x70f00905a4ae0a91,0x29770f29029670f5,0x96ae5ae0970f870f,0xf297ae0961d02fde,0x61d29d961d290a70,0x99ae61d8ae290929,0xaae093ed61d29092,0x2592020ad213d229,0x3d0ad20b70f20259,0xbae12e0ad61e2021,0x1de90f979d0c70f0,0x91009d70f071de97,0xaf9095ef90f9caef,0xaee70ff909f9dae9,0xde9e6d71d099df9c,0x971de971da99a017,0xaea9d2d1b024d9af,0xe8964ef70f1dc9ae,0x101da0be189021fa,0xa929a9091be0189,0xf080f0a929a90a9,0x981d0280f1ada918,0xed29e79a91bee2d0,0xd0981d73e63e2bee,0x81d5be4be3bea9e2,0x6be092ed81d7ae09,0x6978d995c3c0981d,0x696a67d1a269298e,0x697be47e5c380f24,0x925c23c246999694,0x2467d269269278d9,0x6924a6929925cb4e,0xe37e5c480f242b92,0x50546999694698b,338181]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x4 : List (List Nat) := decS stop_W 32 [0x25a94173025a916,0x60d417370251f973,0x30902f8d41730902,0x41cb7309050d2417,0xa73070d254630902,0x85d2518730541cbf,0x25163009d2541730,0x73001d254173001d,0x25410c8730251cb8,0x254173025ea10a73,0x73025a914973019d,0x54195d730e2d2541,0xc7302541a5d7302,0x830251ec87370251,0x5891872a3025410a,0xa8730254129d7302,0x30254139d730251f,0x24162a30254191d8,0x730902489173032d,0x3090241fa]
set_option maxHeartbeats 0 in
theorem stop_I8x4 : LevelN true stop_T 8 stop_D8x4 := levelStep_fast (nl := 615) (nx := stop_X7) (decH stop_P8 605 [0xf69680f580f6cb2d,0xe6c396ab6d392780,0xc212b2d239693997,0x1239b6d212114e26,0x9212880f125926c2,0x1391396c87e1392b,0xa1019913a980f14a,0x92ad01202df1d014,0xbebbeabe01fb9be8,0xd01a80f101c9dbec,0xfc80f1b80f017ace,0x80f10601091c9d80,0xf1091c917a0f80fe,0x9010101c93ad1090,0x9c9085ec90c9ebec,0xdc9ebe0fbec91c90,0xb105ad2ad6d4b04a,0xdc1c902a4b04b1b4,0x1ce2900ce1d2d1b0,0x4516e42ce76ed6e5,0xe2745c5ef9e9be29,0xd4ad874ce269273c,0x505050151506999,0xad1aebbe29432429,0x529543246a31a246,0xabe29525252526ad,0xe3234252525250ae,0x6ce3010d37ad35c,0x7d5ad7ad35ce37ad,0x286b27287ce28031,0xd1ac42d41327d878,0x94141468d1415c9c,0x9290f43190f42692,0x2942942942940942,0x146cfcd148ad62d4,0x490fcdd414390f14,0x31313fdd01020b91,0x1590f1313131316a,0x7b690f7013a8d13,0x75a790f0d9800987,0x1013a213a59d1890,0x5151515012120189,0xe69ce36268ce0151,0xe890f60626065bac,0x60659606060a6d8c,0xa736abce731a3ac3,0xa3032e30c7db7d3d,0x70aad77d307d9add,0x597070d9100910ac,0x95d0dacce8707070,0x70d91009108ad707,0x196196219660d190,0x1961960196261906,0x6ee6e42942954626,0x909294536e4dce58,0xfcec9ecec9429092,0xd145e35ec91c9ece,0x42ec91c9badc92d,0xd0deb4d15d1c93ad,0x900de96d01bad19a,0xd01eb1cade4e88dc,0xc912de01de1c2dba,0x4ad12de0990f1091,4112]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x5 : List (List Nat) := decS stop_W 32 [0x7637021630254296,0x3702417325d70251,0x50b163090241ec76,0x4891830254a16302,0x49d3025417993025,0x4122d8d0d3025417,0x3025442d1835a025,0x969930254111d859,0x72a370251737051f,0x302411976302410a,0x254175c30254176,0x630221d41fa759d3,0x2541cb830221d41,0x85930254152d8993,0x518c1d7370254169,0xc1730254c0d17302,0x25410a830231d43,0x4983702541f0d837,0x251811d73702541,0x302540b173]
set_option maxHeartbeats 0 in
theorem stop_I8x5 : LevelN true stop_T 8 stop_D8x5 := levelStep_fast (nl := 615) (nx := stop_X7) (decH stop_P8 765 [0xf56aa90f57c56a5,0xe7cc9df7d57cabb9,0x33e3de7cab74e5e3,0xe5deab4de94e51e5,0xed0e60ea6e06def2,0xd0ea06ae3916d7d,0xdea044d39030dcb2,0xfade3909de8de22,0xf213a39d90feac9,0x2a8d1214a1201e9,0xe6d790c4d25d6de,0x930d20dd0dc0d84d,0x2be79ea7949e39e3,0x9790bde11ef907e0,0x5ae3926da8ecde0f,0x4d39d0dcbc0d0ea0,0xe39ededde32dea03,0xa790a0ff90fdbdfd,0xc91c913a391ad79e,0x911a0f8901c91c91,0xd2a0fac01010101c,0xf3696a31adad339,0x36930ee67e39d43a,0x49d4a0f8ad469369,0x49b7e49d491aead3,0xee2eeaa1eeaa4969,0xaa75e0aa10aaa01,0x20aa0aa76d0aa62e,0x3d0eb01c2d01b019,0x215a0f0123ee0aa5,0x6202c2b2e6201020,0x259206cc23992dcc,0x23924966a0f20259,0x5a9013113d03113d,0x923da95a923d7a0f,0xeea90a905a92a90a,0x40a00a8a0f40a404,0xe0a40a43987d0a39,0xf9b4a40a40a48d7,0x4a9b03b02df1d09a,0xad29dd9d7def7e9b,0xbdaa0f0bd5ee20f,0x99239200bd23928d,0xda3d20239260d202,0x8be40239239239b3,0xc1d05a00ee6ee7be,0x98d04ca0fba0f009,0x9ec298ae04be679e,0xf61ada9da0f6f6da,0x60962960629a9ea0,0x90a9ec068b67ee60,0x603fd83e8dedde6a,0x8b8ee066be99e090,0x67ed5ed8b0aae09,0x4346e0294098b096,0x4294ae4294294342,0x901fa0f429429409,0xb0f070d98701020b,0x2e0ccebfdcfd3090,0xa032b0f1b0f09039,0xaa0aa10aaa09eea,0xa9ee0aae7d0aaaee,0xdc01d2d01b0b920a,0xa969a969a91bda90,0x9a969a93a969a929,0x69a969beea969a96,0x793bb07939799ca9,0xbb9c790793790790,0xbde9d790790797fd,0xefde79bb58e27922,0x1e63dcee79041e27,0xb7d3836a3b0f732f,0xe837399304b0fc7d,0x3870eee0cd30fdde,0x8fee3705b0f70759,0xd7020e74d30fe02e,0x28901717101d913b,0x901313a1fe1dad31,0x8d10fc13d4d35d18,0x9509950315906d0c,0x9511d50505050509,0x2890505011d0509,0xb0f03a2fe10eadb9,0x10b0da0d1890496,0xb0f7a0d3fe31e34d,0xc749a7d97d3876a7,0xf7493494fe87494,0x49b0f74723877b8b,0x7e8349ce74dad387,4419301]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x6 : List (List Nat) := decS stop_W 32 [0x544a173025469d17,0xd735a05410a7302,0x3725418735a0541f,0x5184b7302518a5d7,0x4188309024187302,0x9930254188593025,0xa410a830902414b7,0x3025a9414983025e,0x702541835a702517,0x417593090241735a,0x930541ec79930902,0x41fa759305489175,0x177c302541759305,0x7025169779d30254,0x5d2417635a024173,0xd73702510a7630b,0x370251497370251f,0xd254173050d25187,0x2a302c5d54183085,0x3089d25417]
set_option maxHeartbeats 0 in
theorem stop_I8x6 : LevelN true stop_T 8 stop_D8x6 := levelStep_fast (nl := 615) (nx := stop_X7) (decH stop_P8 672 [0xb0f7070290092970,0xead38749723877ba,0x149349a7e8349769,0x90141474d1415914,0x87b2803029bb0f02,0xd82828282872382,0xf806acb0f70232d,0x749eb0f95d0dadb,0xa7d97d3874970707,0x4bd8749739749769,0x2a03de5fefb49349,0xacaf0de0dc92a0c9,0x3d2af4effd01fa12,0x5ad2a09ad2afb03,0xaa4d31d21df0de0d,0xbd2a38d57d01fa12,0x72dfa08102a02a04,0x515023d4de506fe1,0x515fb0f050505059,0x7fe050570d050aad,0x5de8fe43d0137d01,0x20287d10e90d08c0,0xd90d08c43d0b90b9,0xd08c0b90b92c0280,0x2ac92a7a9fe08c72,0x33d15e602ac92a0,0x1d7a16092a09612a,0x4bd19d18d2a9fe0,0x2a02a01d7a60a2a,0xcd142d3417a8602a,0x8d1468d58d1415c8,0x52d62d52d4141595,0xf1414146cecd14b9,0xfe1bdd4141c0f0c0,0x240d00db6e046d1a,0x2fee0300d031afe0,0x305917e036d1020,0xcad02c0f0305950d,0xf01a1d01cfebfe01,0xb33d92d010a103c0,0xb01009009f8d0100,0xd0290294c0f02900,0x23d1991d19591969,0xe591991d19695919,0xd1991d199a598a65,0x92691969aad05d55,0xd89d8acad91d2a91,0x2df5e6953d8a1991,0x2015c0f5a0590598,0xe595bd6c0fa9d010,0xa29a26ce313e234c,0xddae9afbe5bd9a29,0xd0a69a9aee9a595b,0xf599a7c0fa969e7,0x905a0202020a218c,0x96bb9c0d90100900,0x9c2394c639997909,0xec6e0ade3908ebb,0xe2bd73de9d5ee029,0xe0fe09c0f39239b1,0xa85d03bedfe69eba,0x4290dfeac0f7cd05,0xc0fdc0fcc0fbc0f0,0x4ec094d945a0409e,0xaefe1891094094ed,0x8d18910ffefc0f13,0x11d0000ffca5d0d,0x9011d0000f099099,0xf03a100f1890309,0x80e44d010890490d,0x11d0f13131313b0d,0xf19219050505ac50,0x3d0f319219b5e2d0,0x3192192193630190,0x1316a3159314d0f1,0x1d910913]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x7 : List (List Nat) := decS stop_W 32 [0x2d51873099d25417,0x1730260d5187302f,0x254152d73005d254,0xd7d0d99302541830,0x543c10c7302541a9,0xc7309024b9d1732,0x3090243c17630241,0x302fc41630902186,0x251a469902541497,0x1fa7302541c9d730,0x30231d4163060d54,0x3725186372543c17,0x2541830254111d7,0x630254145d72a35a,0x3025180d65960241,0x442d1730254180d7,0x1730254d9d173025,0xd541fa73050d5489,0x1f98303954163050,3605076]
set_option maxHeartbeats 0 in
theorem stop_I8x7 : LevelN true stop_T 8 stop_D8x7 := levelStep_fast (nl := 615) (nx := stop_X7) (decH stop_P8 566 [0x9950131310131313,0x10d51fd200f5d0f5,0xffe3059dd06d0f50,0xce18916a2ce89131,0x12189149bed01dad,0x109101216a16a15a,0x29a26bd21bd201d9,0x6bd29a2697d0f259,0xe6bd9a7fe26921bd,0xc7e646469a699acf,0x49608d0f604646cc,0x404d9409244983d6,0xd0f1070707b07042,0x10917bdad0f10919,0x300f010917bd67bd,0xfcd0fbd0f0090ca0,0x7967959e27d0300,0xd01ed0f1fb1dd0f1,0xdee400ffb010109,0x1fa1ca31d21d200f,0xda1010fb4fe4dd0,0x9c3e0500f1e1dfa,0xbef3e59d2020a3e,0xfd0f09d90904e20,0xf8bd0c414145a414,0xfdb959eb8bdb90e0,0x9bd72eb3ebce5fd8,0xf2e0f1e0f8bd59eb,0x59e8efceeb9bd3e0,0x800987034e2ee9bd,0xce1600f1313070d9,0xed01316ad31600f1,0xbd54ea9e3094e0f8,0xe0f09d90903b9e03,0xd823277ce276b705,0x6b351dabd6b23284,0x330d51d6bf2df3d3,0x2d70d3fad2ad2d5d,0x93877b6e0f72bd2f,0x34933d8494c74973,0xf05020507e0f049,0x196cd05a0700f070,0x20800f050208e0f,0x21800f0d91009103,0x29a9d189d299e0f0,0x89e94d37d16d26d1,0x5dbee14ee5be900f,0xc8e12919ae2969d8,0xf8eea1d900f15a,0x9729ae0fc1d06e1a,0x7be0f46a71ab8d72,0x9743aedbe2947294,0xd72974ce0f747272,0x2aecbe29426e74b8,0xf378a877bde0f74,0xe88ac1e378a769ee,0xd980098708a38abf,0x3adfe0f3ce373070,0xbc0705907032379d,0x2c5d33b3593bbc59,0xdb59bde28e3b2323,0x13a21214a13fee1e,0x1214a013213a0f0f,0x2d20102ad1212e4d,513]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x8 : List (List Nat) := decS stop_W 15 [0x3025187593025187,0x19a62a025414b799,0xd417302411963024,0x30254f9d173025e9,0x2541bc73025b416,0x6a416302541d5d73,0x298730253c187302,0x86370541f9730254,3155241]
set_option maxHeartbeats 0 in
theorem stop_I8x8 : LevelN true stop_T 8 stop_D8x8 := levelStep_fast (nl := 615) (nx := stop_X7) (decH stop_P8 269 [0x70deee1c00fb00f,0x94d010b00f1f0f03,0xd80d08cd00f43d01,0x1d08c043d0b92c6d,0x1d827275a2708ce,0x917a12b12b1e8d23,0xe0ce11dee8d097ad,0xa17a500f6fe18e68,0xf3f0f2f0fecf8d7,0x97f0f06f0f5f0f4f,0xae0f8eec8b7ee8b0,0x8b4fd93e9deedee,0x70505056ed8ba00f,0x98f0f0702900929,0x4eefe1fe69296929,0x92909c4eace41cda,0x469296929699f0f0,0x914bf0fb94af0f2,0x1d41482d1414d914,0xee141d91091b912c,0xe6924e09cf0f4143,0xa78ed2e100f2fe66,0x7da77a697ad9097,0x7d3877b70da3bd87,0xeabdb9d387abefdf,0x323e5fe83abe9efa,0xe4d2024ae2e8feab,0xa205912d20df0f9b,0xe20fadd9d2029b24,0x2008d2cde38e9bd9,0xdabdb9d57c6a5cee,0xfef0f57cab3ddc9,0xf7cab001f56aff,0xbc00ffbd8dd5fed4,0x88ed00fa]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8 : List (List Nat) := (((stop_D8x0 ++ stop_D8x1) ++ (stop_D8x2 ++ stop_D8x3)) ++ ((stop_D8x4 ++ stop_D8x5) ++ (stop_D8x6 ++ (stop_D8x7 ++ stop_D8x8))))
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := (LevelN_append (LevelN_append (LevelN_append stop_I8x0 stop_I8x1) (LevelN_append stop_I8x2 stop_I8x3)) (LevelN_append (LevelN_append stop_I8x4 stop_I8x5) (LevelN_append stop_I8x6 (LevelN_append stop_I8x7 stop_I8x8))))
def stop_X8 := toC16 stop_D8
set_option maxHeartbeats 0 in
theorem stop_N8 : 271 = stop_D8.length := by decide +kernel
def stop_P9 : List (List Nat) := [[0,25,15,1,4,20,7,40,43,41,14,133,11,238,102,17],[142,804,886,913,65,770,898,728,851,849,892,922,908,171,279,763],[143,765,284,823,824,759,686,808,136,919,810,267,803,833,899,307],[894,174,270,266,331,69,465,573,88,19,518,714,715,797,778,716],[678,888,705,706,769,829,719,772,730,736,900,699,806,762,776,764],[777,676,818,816,713,677,773,870,760,830,902,672,21,750,741,860],[688,872,695,873,696,874,680,679,739,682,681,712,768,897,718,729],[771,751,743,861,691,842,697,843,698,844,347,737,707,720,658,721],[745,701,323,738,752,746,850,335,717,740,710,753,747,312,693,668],[694,700,731,685,807,875,809,796,853,854,855,856,311,857,505,907],[788,889,890,881,805,911,912,305,895,786,865,866,862,864,655,822],[836,863,813,814,789,819,551,89,791,277,289,758,891,669,868,131],[877,711,901,670,882,811,659,432,767,779,774,761,871,831,915,742],[689,817,690,785,828,709,869,744,692,909,910,757,924,754,838,657],[858,798,781,780,702,755,846,820,662,918,733,782,847,735,799,859],[800,784,783,703,756,848,821,664,921,801,674,840,825,775,661,923],[815,876,683,724,793,684,725,766,671,878,802,656,841,896,879,708],[925,839,792,852,880,666,845,790,795,794,904,903,812,832,673,358],[826,905,837,883,734,663,317,906,884,827,885,749,920,303,887,660],[787,722,748,914,727,675,867,893,726,665,704,834,835,687,667,723],[916,917,732]]
def stop_D9 : List (List Nat) := decS stop_W 22 [0x30254173025410c7,0x370251663024162a,0x25410a737025417,0x41497302541f0d73,0x18735a0254173025,0x173025414b730254,0x2543c173050d254,0x260d541730251863,0x2541759302541730,0x1cb7309024169930,0xa730254891730254,0x302541ec7302541f]
set_option maxHeartbeats 0 in
theorem stop_I9 : LevelN true stop_T 9 stop_D9 := levelStep_fast (nl := 271) (nx := stop_X8) (decH stop_P9 826 [0x7d27d5a359896793,0x37a99326a47d3233,0x32c5a37918a57d01,0xc605c4c3c8969936,0xc9a67d038c5a7c36,0xaa91ecdcccbcac69,0xd20d10d00d9a1fc9,0x7d87d2aa6277d130,0xc7d8aba6b7da7d19,0xd50d40de7da91d7d,0xda0d90d80d70d60,0xd08d19f7d18cc0db,0xd11d101df0de0dd0,0x1938d21d128d1918,0x59b931d158d48dca,0x1d61d51da0d41db9,0x98d88d78d68d81d7,0x8c9a1d91d7b8da8d,0x9d8dc8dc1db1d7d9,0x2df1d6e1dd1db95,0x952d42d32d22d12d,0xc67897989d9c9f9e,0x90d82db9772d62dc,0x2e8dc2db2da2d92d,0x29d19d2da609df8d,0x8e9e2dd2d749d39d,0xd59dba603df2d7f9,0x89d79dea313d3769,0x9dc9db9d6aa9d99d,0xa0a30adf9d29e9dd,0x13d10b1ad391323f,0xc2d3233d323d2293,0x3d30d3953d43d81d,0x20a32301d2973d36,0x2ad593d53932383d,0x3d593d15ad4ad3ad,0x3d510b3da1de2d4a,0xad1b3e3d31d3d51c,0xdaad8a9ad8ad7ad6,0xfadead2bdadcadba,0xe3d1a1320b0bd323,0xc1d03d04d3f3d2b3,0x1d12b34d3124d14d,0x2d050544dfa1a132,0x2bd1bd64d54d61da,0x74d10d4bd3bd3bda,0xa094d50e0d84d44d,0x105d3da4d00a290,0x2a47bd6bd815bd4b,0x9e923b8bd424497a,0x95b4abd9bd09459f,0x4dd4dc4db4d44980,0xc4c3cd9c9f9e92ae,0xd4909f4d4ecdc095,0x915d43d54d4b0d05,0x4246b135d14d25d0,0xbdbdcbd1b427bbbd,0x46b35da91fbdebd5,0x6ba916cf4d72d62d,0x5d8b163d74d4145d,0xd4f1d6023a065d25,0x50d75d55d0460c4,0x16a1cdda0cd03a4a,0xb082a47a012cdaa0,0x2ea5cd0204cd3cd9,0x9b11b6cd01079990,0xc9902a52d42d32d4,0x7cd8080d85d9b04b,0xc9bcdacd9cd8cd49,0x9849dcdccd0959d9,0xb5d64da5dc0d95d4,0x4dd5db3dc5d0953d,0xdfcd5e5decd5e5d2,0xd92d4f5d2dd1dd0d,0xdd539400d39a5d51,0x4dd529d0d06d5293,0x5ab6dd3994d515dd,0x1dd2d69526d6916d,0x698dd7dd1c5d15d9,0x136dabadd9dd7baa,0x15146da4d69ab11d,0x1cdd0b4bbdd6956d,0xf2d76d066dbbddd5,0xddedd01d5d25db1d,0x86dbb1ed5b0edbaf,0x20156d0ca2edbb1,0xd4ed1a1a13ed024b,0x2d85db6da6d75d96,0x95ed7c95d05d41d8,0x4d06d45dfccb6ed1,0xb8ed197ed73dc6d8,0xd86dcb31dc3d36dc,0xd6d2aed9edca1934,0xdedcedbed2db28b2,0x2d64f6d2dbd6de6d,0xb6ddb264646e4d42,0x7d204d76de6d270d,0xd2eb24a207deed20,0x65d2ebfb1fd0fdfe,0xb9c2cb4de1dd1d0c,0x6d23d240d96deb2f,0x1c024a0f3d66dfb1,0xfdea08b3a03fd2fd,0x4a17b6fd015fd3b4,0x2d02d0f6d23a021c,0x6d1c00cac0d4d0c1,0x3d26d33df5d060da,0xd5fa8fd7fd517d5a,0xd471db2d0517d19f,0xdf0dc6d50420d0b5,290179]) stop_cfg stop_I8 stop_N8 rfl (by decide +kernel)
def stop_X9 := toC16 stop_D9
set_option maxHeartbeats 0 in
theorem stop_N9 : 22 = stop_D9.length := by decide +kernel
def stop_P10 : List (List Nat) := [[21,25,49,674,666,675,673,667,659,658,664,668,655,656,665,672],[657,669,663,676,660,670,661,671,662]]
def stop_D10 : List (List Nat) := decS stop_W 1 [50484246]
set_option maxHeartbeats 0 in
theorem stop_I10 : LevelN true stop_T 10 stop_D10 := levelStep_fast (nl := 22) (nx := stop_X9) (decH stop_P10 27 [0x3929190987654302,0xa999897969059491,0xf9e9d9c91b9]) stop_cfg stop_I9 stop_N9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_I10 (by decide +kernel)

def T_raw : Nat := 18446724432818529059
def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [8]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 5) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130520__k13
theorem PEqualNP.Outside.V_meta_130520__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446724432818529059 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446724432818529059 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := ⟨PEqualNP.Outside.V_meta_130520__k13.upper, PEqualNP.Outside.V_meta_130520__k13.lower⟩
