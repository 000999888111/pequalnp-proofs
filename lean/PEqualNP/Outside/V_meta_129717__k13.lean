import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129717__k13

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

def s1_T : Nat := 0x1a1a1a1a1a1a1a1a
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Y (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM (toC16 s1_t.cuts) (toC16 (s1_t.kws.map mkKwM)) := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xeeeeeeeeeeeeeeee,0x4444444444444444,0xeaeaeaeaeaeaeaea,0xb0b0b0b0b0b0b0b0]]
def s1_P1 : List (List Nat) := []
def s1_D1 : List (List Nat) := decS s1_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s1_I1 : LevelN true s1_T 1 s1_D1 := levelStep_fast (nl := 0) (nx := []) (decH s1_P1 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_X1 := toC16 s1_D1
set_option maxHeartbeats 0 in
theorem s1_N1 : 2 = s1_D1.length := by decide +kernel
def s1_P2 : List (List Nat) := [[0,1]]
def s1_D2 : List (List Nat) := decS s1_W 4 [0x1063150310431303]
set_option maxHeartbeats 0 in
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := levelStep_fast (nl := 2) (nx := s1_X1) (decH s1_P2 2 [16]) s1_cfg s1_I1 s1_N1 rfl (by decide +kernel)
def s1_X2 := toC16 s1_D2
set_option maxHeartbeats 0 in
theorem s1_N2 : 4 = s1_D2.length := by decide +kernel
def s1_P3 : List (List Nat) := [[2,3,0,1]]
def s1_D3 : List (List Nat) := decS s1_W 1 [4611]
set_option maxHeartbeats 0 in
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep_fast (nl := 4) (nx := s1_X2) (decH s1_P3 4 [12816]) s1_cfg s1_I2 s1_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_I3 (by decide +kernel)
def s2_T : Nat := 0x606060606060606
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Y (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8,16,32,64,128]
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM (toC16 s2_t.cuts) (toC16 (s2_t.kws.map mkKwM)) := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c]]
def s2_P1 : List (List Nat) := []
def s2_D1 : List (List Nat) := decS s2_W 2 [5514802]
set_option maxHeartbeats 0 in
theorem s2_I1 : LevelN true s2_T 1 s2_D1 := levelStep_fast (nl := 0) (nx := []) (decH s2_P1 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_X1 := toC16 s2_D1
set_option maxHeartbeats 0 in
theorem s2_N1 : 2 = s2_D1.length := by decide +kernel
def s2_P2 : List (List Nat) := [[1,0]]
def s2_D2 : List (List Nat) := decS s2_W 4 [0x163501340230233]
set_option maxHeartbeats 0 in
theorem s2_I2 : LevelN true s2_T 2 s2_D2 := levelStep_fast (nl := 2) (nx := s2_X1) (decH s2_P2 3 [1]) s2_cfg s2_I1 s2_N1 rfl (by decide +kernel)
def s2_X2 := toC16 s2_D2
set_option maxHeartbeats 0 in
theorem s2_N2 : 4 = s2_D2.length := by decide +kernel
def s2_P3 : List (List Nat) := [[1,0,2,3]]
def s2_D3 : List (List Nat) := decS s2_W 1 [531]
set_option maxHeartbeats 0 in
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := levelStep_fast (nl := 4) (nx := s2_X2) (decH s2_P3 4 [12816]) s2_cfg s2_I2 s2_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_I3 (by decide +kernel)
def s3_T : Nat := 0x38c038c038c038c
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5555555555555555,4,[1,3,2],false)]
set_option maxHeartbeats 0 in
theorem s3_y0 : SliceProp true s3_R s3_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_y1 : SliceProp true s3_R s3_T (0x5555555555555555,4,[1,3,2],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
theorem s3_Y : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_y0,s3_y1,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,2)]),(0,[(1,0,1)]),(1,[(2,0,2)]),(0,[(3,0,1),(3,3,2)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(0,1,2),(1,3,0)]),(1,[(1,1,2)]),(0,[(3,1,2)]),(1,[(2,1,2)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,7,8,9],[0,1,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Y (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,128,256,512]
def s3_QM : List Nat := [1,2,16,32,64,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 12 12 2047 5 11 2048 0x100200400801 0x7fffffffffffff s3_PM s3_QM (toC16 s3_t.cuts) (toC16 (s3_t.kws.map mkKwM)) := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0x3300330033003300,0xcc00cc00cc00cc,0xc0c0c0c0c0c0c0c0,0xf000f000f000f000,0xfff0fff0fff0fff0,0xc0c0c0c0c0c0c0c,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xcc00cc00cc00cc00,0x3030303030303030,0xf000f000f000f0,0xf000f000f000f00],[0xccc0ccc0ccc0ccc,0xf0c0f0c0f0c0f0c0,0xfcccfcccfcccfccc,0xcf00cf00cf00cf00,0xff30ff30ff30ff30,0x30f030f030f030f0,0xfcf0fcf0fcf0fcf0,0xf0c0f0c0f0c0f0c]]
def s3_P3 : List (List Nat) := [[8,5]]
def s3_D3 : List (List Nat) := decS s3_W 9 [0x8910430454230794,0x1043a91042993042,0x42d9104210c94b93,135401]
set_option maxHeartbeats 0 in
theorem s3_I3 : LevelN true s3_T 3 s3_D3 := levelStep_fast (nl := 0) (nx := []) (decH s3_P3 2 [16]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_X3 := toC16 s3_D3
set_option maxHeartbeats 0 in
theorem s3_N3 : 9 = s3_D3.length := by decide +kernel
def s3_P4 : List (List Nat) := [[1,0,2,3,13,11,7,15,12,9,4,14,20,19,18,17],[16,6,10]]
def s3_D4 : List (List Nat) := decS s3_W 12 [0x3105237105231605,0x2193105231009582,0x9052310452923105,0x3104952310552313,0x231069523105952]
set_option maxHeartbeats 0 in
theorem s3_I4 : LevelN true s3_T 4 s3_D4 := levelStep_fast (nl := 9) (nx := s3_X3) (decH s3_P4 34 [0x323219109876010,0x415949014039291,0x599510897969]) s3_cfg s3_I3 s3_N3 rfl (by decide +kernel)
def s3_X4 := toC16 s3_D4
set_option maxHeartbeats 0 in
theorem s3_N4 : 12 = s3_D4.length := by decide +kernel
def s3_P5 : List (List Nat) := [[1,0,12,16,15,21,19,17,20,18,13,14,22,23]]
def s3_D5 : List (List Nat) := decS s3_W 1 [143620]
set_option maxHeartbeats 0 in
theorem s3_I5 : LevelN true s3_T 5 s3_D5 := levelStep_fast (nl := 12) (nx := s3_X4) (decH s3_P5 17 [0x1909876543201010,4798761]) s3_cfg s3_I4 s3_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_I5 (by decide +kernel)
def s4_T : Nat := 0xbcbcbcbcbcbcbcbc
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Y (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,128]
def s4_QM : List Nat := [1,2,64]
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM (toC16 s4_t.cuts) (toC16 (s4_t.kws.map mkKwM)) := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a0,0x5050505050505050,0x8888888888888888,0x4444444444444444,0x7070707070707070,0x4c4c4c4c4c4c4c4c]]
def s4_P1 : List (List Nat) := []
def s4_D1 : List (List Nat) := decS s4_W 2 [1581170]
set_option maxHeartbeats 0 in
theorem s4_I1 : LevelN true s4_T 1 s4_D1 := levelStep_fast (nl := 0) (nx := []) (decH s4_P1 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_X1 := toC16 s4_D1
set_option maxHeartbeats 0 in
theorem s4_N1 : 2 = s4_D1.length := by decide +kernel
def s4_P2 : List (List Nat) := [[1,0]]
def s4_D2 : List (List Nat) := decS s4_W 4 [0x1063105310431033]
set_option maxHeartbeats 0 in
theorem s4_I2 : LevelN true s4_T 2 s4_D2 := levelStep_fast (nl := 2) (nx := s4_X1) (decH s4_P2 2 [16]) s4_cfg s4_I1 s4_N1 rfl (by decide +kernel)
def s4_X2 := toC16 s4_D2
set_option maxHeartbeats 0 in
theorem s4_N2 : 4 = s4_D2.length := by decide +kernel
def s4_P3 : List (List Nat) := [[2,3,0,1]]
def s4_D3 : List (List Nat) := decS s4_W 1 [4131]
set_option maxHeartbeats 0 in
theorem s4_I3 : LevelN true s4_T 3 s4_D3 := levelStep_fast (nl := 4) (nx := s4_X2) (decH s4_P3 4 [12816]) s4_cfg s4_I2 s4_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_I3 (by decide +kernel)
def s5_T : Nat := 0x2e2e2e2e2e2e2e2e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Y (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM (toC16 s5_t.cuts) (toC16 (s5_t.kws.map mkKwM)) := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P2 : List (List Nat) := []
def s5_D2 : List (List Nat) := decS s5_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s5_I2 : LevelN true s5_T 2 s5_D2 := levelStep_fast (nl := 0) (nx := []) (decH s5_P2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_I2 (by decide +kernel)
def s6_T : Nat := 0xacacacacacacacac
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Y (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM (toC16 s6_t.cuts) (toC16 (s6_t.kws.map mkKwM)) := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P2 : List (List Nat) := []
def s6_D2 : List (List Nat) := decS s6_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s6_I2 : LevelN true s6_T 2 s6_D2 := levelStep_fast (nl := 0) (nx := []) (decH s6_P2 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_I2 (by decide +kernel)
def s7_T : Nat := 0x1ada1ada1ada1ada
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xff00ff00ff00ff,4,[1,0,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,3,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[3,0,1],true)]
set_option maxHeartbeats 0 in
theorem s7_y0 : SliceProp true s7_R s7_T (0xff00ff00ff00ff,4,[1,0,2],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_y1 : SliceProp true s7_R s7_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_y2 : SliceProp true s7_R s7_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_y3 : SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f0,3,[3,0,1],true) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
theorem s7_Y : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_y0,s7_y1,s7_y2,s7_y3,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[]),(1,[(0,1,2),(1,3,0)]),(0,[(0,0,2),(3,3,1)]),(0,[(0,0,2)]),(1,[(0,1,2)]),(0,[(0,0,1)]),(1,[(3,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Y (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,64,128,512,2048,4096]
def s7_QM : List Nat := [1,4,32,256,1024,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff s7_PM s7_QM (toC16 s7_t.cuts) (toC16 (s7_t.kws.map mkKwM)) := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c0,0xeaeaeaeaeaeaeaea,0x2a2a2a2a2a2a2a2a,0x8888888888888888,0x4444444444444444,0x5050505050505050,0xa0a0a0a0a0a0a0a0,0x3030303030303030]]
def s7_P3 : List (List Nat) := [[4,5]]
def s7_D3 : List (List Nat) := decS s7_W 4 [0x4105341036410544,4166]
set_option maxHeartbeats 0 in
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P3 4 [4112]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_X3 := toC16 s7_D3
set_option maxHeartbeats 0 in
theorem s7_N3 : 4 = s7_D3.length := by decide +kernel
def s7_P4 : List (List Nat) := [[1,6,7,0,12,11,8,9,10,13]]
def s7_D4 : List (List Nat) := decS s7_W 7 [0x3285103275103425,0x9510424103209510,0x10229410321]
set_option maxHeartbeats 0 in
theorem s7_I4 : LevelN true s7_T 4 s7_D4 := levelStep_fast (nl := 4) (nx := s7_X3) (decH s7_P4 19 [0x3210098762102154,12336]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
def s7_X4 := toC16 s7_D4
set_option maxHeartbeats 0 in
theorem s7_N4 : 7 = s7_D4.length := by decide +kernel
def s7_P5 : List (List Nat) := [[3,1,0,2,11,12,15,13,10,14,16]]
def s7_D5 : List (List Nat) := decS s7_W 1 [66340]
set_option maxHeartbeats 0 in
theorem s7_I5 : LevelN true s7_T 5 s7_D5 := levelStep_fast (nl := 7) (nx := s7_X4) (decH s7_P5 18 [0x191210980726514,771]) s7_cfg s7_I4 s7_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_I5 (by decide +kernel)
def s8_T : Nat := 0x1aa01aa01aa01aa
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s8_y0 : SliceProp true s8_R s8_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
theorem s8_Y : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_y0,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Y (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,128,256]
def s8_QM : List Nat := [1,4,16,64,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff s8_PM s8_QM (toC16 s8_t.cuts) (toC16 (s8_t.kws.map mkKwM)) := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s8_P4 : List (List Nat) := [[0]]
def s8_D4 : List (List Nat) := decS s8_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s8_I4 : LevelN true s8_T 4 s8_D4 := levelStep_fast (nl := 0) (nx := []) (decH s8_P4 1 [0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_I4 (by decide +kernel)
def s9_T : Nat := 0xac80ac80ac80ac8
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,3,2],false),(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s9_y0 : SliceProp true s9_R s9_T (0xaaaaaaaaaaaaaaaa,3,[1,3,2],false) := mkSlice (w := 1) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_y1 : SliceProp true s9_R s9_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s9_B s5_B s5_L (by decide +kernel)
theorem s9_Y : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_y0,s9_y1,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Y (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,64,128,512,2048]
def s9_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff s9_PM s9_QM (toC16 s9_t.cuts) (toC16 (s9_t.kws.map mkKwM)) := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xcc00cc00cc00cc,0xa0a0a0a0a0a0a0a]]
def s9_P3 : List (List Nat) := []
def s9_D3 : List (List Nat) := decS s9_W 2 [0x1035410244]
set_option maxHeartbeats 0 in
theorem s9_I3 : LevelN true s9_T 3 s9_D3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P3 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_X3 := toC16 s9_D3
set_option maxHeartbeats 0 in
theorem s9_N3 : 2 = s9_D3.length := by decide +kernel
def s9_P4 : List (List Nat) := [[0,3,1,2]]
def s9_D4 : List (List Nat) := decS s9_W 1 [66340]
set_option maxHeartbeats 0 in
theorem s9_I4 : LevelN true s9_T 4 s9_D4 := levelStep_fast (nl := 2) (nx := s9_X3) (decH s9_P4 4 [12816]) s9_cfg s9_I3 s9_N3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_I4 (by decide +kernel)
def s10_T : Nat := 0x88ba88ba88ba88ba
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Y (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,128,2048,32768]
def s10_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s10_PM s10_QM (toC16 s10_t.cuts) (toC16 (s10_t.kws.map mkKwM)) := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s10_P3 : List (List Nat) := []
def s10_D3 : List (List Nat) := decS s10_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s10_I3 : LevelN true s10_T 3 s10_D3 := levelStep_fast (nl := 0) (nx := []) (decH s10_P3 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_I3 (by decide +kernel)
def s11_T : Nat := 0x28a028a028a028a
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Y (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,128,512]
def s11_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s11_PM s11_QM (toC16 s11_t.cuts) (toC16 (s11_t.kws.map mkKwM)) := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s11_P3 : List (List Nat) := []
def s11_D3 : List (List Nat) := decS s11_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s11_I3 : LevelN true s11_T 3 s11_D3 := levelStep_fast (nl := 0) (nx := []) (decH s11_P3 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_I3 (by decide +kernel)
def s12_T : Nat := 0x1aacd8a01aacd8a
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x3333333333333333,6,[4,0,2,3],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x3333000033330000,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xf0f00000f0f,4,[1,0,3],false),(0xaaaaaaaaaaaaaaaa,4,[3,4,2,1],true),(0x5555555555555555,4,[3,1,2,4],false),(0x5500550055005500,3,[4,2,1],true),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],false),(0x333300003333,4,[0,3,2],false),(0xf000f000f000f00,3,[4,0,1],true),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false),(0xa0a0a0a0a0a0a0a0,3,[1,4,3],false)]
set_option maxHeartbeats 0 in
theorem s12_y0 : SliceProp true s12_R s12_T (0x3333333333333333,6,[4,0,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y1 : SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y2 : SliceProp true s12_R s12_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y3 : SliceProp true s12_R s12_T (0xf0f00000f0f0000,4,[0,1,3],false) := mkSlice (w := 16) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y4 : SliceProp true s12_R s12_T (0x3333000033330000,4,[0,2,3],false) := mkSlice (w := 16) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y5 : SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y6 : SliceProp true s12_R s12_T (0xf0f00000f0f,4,[1,0,3],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y7 : SliceProp true s12_R s12_T (0xaaaaaaaaaaaaaaaa,4,[3,4,2,1],true) := mkSlice (w := 1) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y8 : SliceProp true s12_R s12_T (0x5555555555555555,4,[3,1,2,4],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y9 : SliceProp true s12_R s12_T (0x5500550055005500,3,[4,2,1],true) := mkSlice (w := 8) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y10 : SliceProp true s12_R s12_T (0xc0c0c0c0c0c0c0c0,3,[0,3,4],false) := mkSlice (w := 6) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y11 : SliceProp true s12_R s12_T (0x333300003333,4,[0,3,2],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y12 : SliceProp true s12_R s12_T (0xf000f000f000f00,3,[4,0,1],true) := mkSlice (w := 8) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y13 : SliceProp true s12_R s12_T (0xc0c0c0c0c0c0c0c,3,[0,3,4],false) := mkSlice (w := 2) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y14 : SliceProp true s12_R s12_T (0xa0a0a0a0a0a0a0a0,3,[1,4,3],false) := mkSlice (w := 5) s12_B s5_B s5_L (by decide +kernel)
theorem s12_Y : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_y0,s12_y1,s12_y2,s12_y3,s12_y4,s12_y5,s12_y6,s12_y7,s12_y8,s12_y9,s12_y10,s12_y11,s12_y12,s12_y13,s12_y14,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(12,[]),(10,[]),(14,[]),(6,[]),(7,[]),(11,[]),(2,[]),(5,[]),(8,[]),(3,[]),(4,[]),(0,[]),(1,[]),(5,[(2,0,2)]),(13,[]),(0,[(2,1,3)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(1,[(0,0,2)]),(5,[(1,0,2)]),(0,[(0,1,3),(3,4,2)]),(0,[(3,1,3)]),(0,[(0,1,3),(1,4,2)]),(1,[(3,1,2)]),(1,[(3,0,2)]),(1,[(1,0,1)]),(1,[(0,1,2),(1,0,4)]),(1,[(1,0,1),(2,4,3)]),(1,[(1,0,1),(0,4,3)]),(0,[(1,1,3),(2,4,2)]),(0,[(1,2,3)]),(4,[(0,1,2),(1,3,0)]),(0,[(0,2,3),(1,4,1)]),(0,[(0,2,3),(3,4,1)]),(1,[(0,1,2),(2,0,4)]),(1,[(0,1,2)]),(4,[(3,0,1)]),(0,[(3,1,2)]),(0,[(0,1,2)]),(0,[(1,1,3),(0,4,2)]),(0,[(2,1,2)]),(4,[(0,1,2)]),(0,[(1,1,2)]),(1,[(2,0,1)]),(0,[(3,1,3),(2,1,3)]),(3,[(0,1,2),(1,3,0)]),(0,[(3,2,3)]),(1,[(3,0,1)]),(3,[(0,1,2)]),(3,[(3,1,2)]),(6,[(3,0,2)]),(3,[(3,0,1)]),(0,[(2,2,3)]),(0,[(0,2,3)]),(2,[(1,1,2),(0,4,3)]),(2,[(1,1,2),(0,4,3),(1,0,5)]),(2,[(1,1,2),(2,4,0)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(2,[(1,0,1)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,7,8,10,11,14,15,17,19,21,23,24],[0,2,4,5,6,9,12,13,16,18,20,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Y (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,128,256,1024,2048,16384,32768,131072,524288,2097152,8388608,16777216]
def s12_QM : List Nat := [1,4,16,32,64,512,4096,8192,65536,262144,1048576,4194304,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 61 61 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s12_PM s12_QM (toC16 s12_t.cuts) (toC16 (s12_t.kws.map mkKwM)) := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xaa00aa00aa00aa,0xaa00aa00aa00aa00,0xfcfcfcfcfcfcfcfc,0xffaaffaaffaaffaa,0xffffccccffffcccc,0x3300330033003300,0x5500550055005500,0x3322332233223322,0x3030303030303030,0xeeeeeeeeeeeeeeee,0xfcfc0000fcfc],[0xff000000ff00,0xff000000ff000000,0xfc00fc00fc00fc00,0xffff3300ffff3300,0xee00ee00ee00ee00,0xfaf0faf0faf0faf0,0xf0a0f0a0f0a0f0a,0xccff0000ccff0000,0xffaa0000ffaa,0xffaa0000ffaa0000,0xbbaabbaabbaabbaa,0xfeaafeaafeaafeaa,0xeeee0000eeee,0xeeee0000eeee0000,0xfcfc0000fcfc0000,0xfc00fc00fc00fc],[0x2aa02aa02aa02aa,0x54fc54fc54fc54fc,0x88aa88aa88aa88aa,0xfafafafafafafafa,0x2222222222222222,0x3333000033330000,0x5454545454545454,0x3230323032303230,0x5555000055550000,0xffffaaaaffffaaaa,0xee00ee00ee00ee,0xeecceecceecceecc,0xa8a8a8a8a8a8a8a8,0xab00ab00ab00ab00,0x55aa55aa55aa55aa,0xf0f00000f0f0000],[0xfffff0f0fffff0f0,0xa0a0a0a0a0a0a0a,0xaaaa0000aaaa0000,0xaaaa0000aaaa,0xcceecceecceeccee,0xf0a0f0a0f0a0f0a0,0x3232323232323232,0xcc88cc88cc88cc88,0xcececececececece,0xba30ba30ba30ba30,0xfc54fc54fc54fc54,0xf000f000f000f00,0xffccffccffccffcc,0xff000000ff0000,0xffffff00ffffff00,0xaaaaffaaaaaaffaa],[0x1100110011001100,0xdd00dd00dd00dd00,0xffaaaaaaffaaaaaa,0x3330333033303330,0xccffccccccffcccc,0xeeeecccceeeecccc,0x55ff000055ff0000,0xffffaa00ffffaa00,0xcd00cd00cd00cd00,0xcf8acf8acf8acf8a,0x302030203020302,0xffff3322ffff3322,0xfca8fca8fca8fca8,0x8b8a8b8a8b8a8b8a,0xfff0fff0fff0fff0,0x2200220022002200],[0x22002200220022,0xaa00ff00aa00ff00,0xaa88aa88aa88aa88,0xa0aaa0aaa0aaa0aa,0xaaaaaa00aaaaaa,0xfafaf0f0fafaf0f0,0xff55ff00ff55ff00,0xff550000ff550000,0xfff00000fff00000,0xaaaa00aaaaaa00aa,0xf0fff0f0f0fff0f0,0xafaaafaaafaaafaa,0xcfcccfcccfcccfcc,0xddccddccddccddcc,0x5544554455445544,0x5500ff005500ff00],[0xfa00fa00fa00fa00,0xaaffaaaaaaffaaaa,0xff22ff22ff22ff22,0xffeeffeeffeeffee,0xf500f500f500f500,0x50f050f050f050f0,0xffff00aaffff00aa,0xff00aa00ff00aa00,0xff005500ff005500,0x5550555055505550,0xff00aa00ff00aa,0x5555550055555500,0xfa00fa00fa00fa,0xff00ffaaff00ffaa,0xff0aff0aff0aff0a,0xffaaff00ffaaff00],[0xfff00000fff0,0xaaa0aaa0aaa0aaa0,0xaa00aaaaaa00aaaa,0xaaaaaa00aaaaaa00,0xaaffaa00aaffaa,0xccee0000ccee,0xce00ce00ce00ce00,0xff55aa00ff55aa00,0xfef0fef0fef0fef0,0xee44ee44ee44ee44,0xff54ff54ff54ff54,0xccdd0000ccdd0000,0xffaa00aaffaa00aa,0x10f010f010f010f0,0xfefcfefcfefcfefc,0xa800a800a800a800],[0xcfcecfcecfcecfce,0xccee0000ccee0000,0xdcfcdcfcdcfcdcfc,0x5555aaaa5555aaaa,0x55ff00aa55ff00aa,0x3020302030203020,0xffff0000ffff00,0x3300332233003322,0xa800a800a800a8,0xaa02aa02aa02aa02,0x11aa11aa11aa11aa]]
def s12_P3 : List (List Nat) := []
def s12_D3 : List (List Nat) := decS s12_W 1 [0xa90140d4]
set_option maxHeartbeats 0 in
theorem s12_I3 : LevelN true s12_T 3 s12_D3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P3 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_X3 := toC16 s12_D3
set_option maxHeartbeats 0 in
theorem s12_N3 : 1 = s12_D3.length := by decide +kernel
def s12_P4 : List (List Nat) := [[61,32,3,56]]
def s12_D4 : List (List Nat) := decS s12_W 27 [0x302ea550e919a495,0x140d195304214d5,0x5a218a5300d21653,0x3889c92502a26940,0x4fc25520d30110d5,0x9927a6953802ea53,0xc11953215b4950,0x24b1695324b16a53,0xb91ea502a9926950,0x2a26a530725b530,0xc21695a901a14953,0x18a695093018a501,0x2a75093030d1502,0x93077a5093]
set_option maxHeartbeats 0 in
theorem s12_I4 : LevelN true s12_T 4 s12_D4 := levelStep_fast (nl := 1) (nx := s12_X3) (decH s12_P4 7 [50467344]) s12_cfg s12_I3 s12_N3 rfl (by decide +kernel)
def s12_X4 := toC16 s12_D4
set_option maxHeartbeats 0 in
theorem s12_N4 : 27 = s12_D4.length := by decide +kernel
def s12_P5 : List (List Nat) := [[3,2,1,6,14,0,21,10,4,23,12,27,15,5,62,34],[81,63,79,33,80,61,73,68,40,37,28,9,70,74,86,67],[75,77,65,66,35,71,20,29,30,72,42,87,69,82,76,83],[85,84,78,13,32,64,46,11,45,57,55]]
def s12_D5x0 : List (List Nat) := decS s12_W 32 [0x459253a6042163a6,0x9042166042153a60,0x421b2d630426c66a,0x4215604215c2d630,0x13a6a904219a6a90,0x1604211b3a604b92,0x30c921796304d2d2,0x4b92563e2d04216,0x3d25630f2db92163,0x92553042b2563040,0x139f9530427a530c,0x41395308921d9604,0x9942630413979630,0x256a90421a16302a,0x5630424b1604594a,0x163042db5630427c,0x30425b5304fc2]
set_option maxHeartbeats 0 in
theorem s12_I5x0 : LevelN true s12_T 5 s12_D5x0 := levelStep_fast (nl := 27) (nx := s12_X4) (decH s12_P5 43 [0x191191a071311a1,0x59424ab9b4094495,0x91392a2902910269,0x29953a1943a892a7]) s12_cfg s12_I4 s12_N4 rfl (by decide +kernel)
def s12_D5x1 : List (List Nat) := decS s12_W 32 [0xa021d9530421a66,0x3020c15a90421296,0x30716a63099213b6,0x1619496302a72509,0xda6a6313d0721630,0x663019a194963021,0x6302a799263020c1,0x3099216a630216ea,0xbc1795301a119496,0x5a21663821649604,0x2168a6075a215607,0x1795301291949630,0x4950930713b604cc,0x63216294960e9119,0x9538042db6380726,0x530894139630139d,0x302a42530cb139]
set_option maxHeartbeats 0 in
theorem s12_I5x1 : LevelN true s12_T 5 s12_D5x1 := levelStep_fast (nl := 27) (nx := s12_X4) (decH s12_P5 61 [0xa93704a09202089,0x624a06abbb90a95a,0x91098a4b9292c97a,0xd99a379cb1b9095,0x3919903c91313aa,0x290290db0a9]) s12_cfg s12_I4 s12_N4 rfl (by decide +kernel)
def s12_D5x2 : List (List Nat) := decS s12_W 32 [0x89c92163099427a6,0xcbeb15a980421630,0x421630423d139630,0x16342295796333d0,0x30b92143d6301c42,0x3804b9260a041395,0x638894266380c925,0x5804e921639c0426,0xa042139630eb1d9,0x538042b26348c255,0x63021d979634215b,0x6044a2156044a216,0x53053d2166307265,0x3079927a63000d21,0x9011949509921695,0xa211b6044ab9216a,0x3072163d6044]
set_option maxHeartbeats 0 in
theorem s12_I5x2 : LevelN true s12_T 5 s12_D5x2 := levelStep_fast (nl := 27) (nx := s12_X4) (decH s12_P5 74 [0x731713e9504ba49,0xca89026025391205,0x50218eb3130e9e92,0x64ead905dafb5202,0x1b0bba02fa29afa,0x149379101b0b6a8a,25834]) s12_cfg s12_I4 s12_N4 rfl (by decide +kernel)
def s12_D5x3 : List (List Nat) := decS s12_W 32 [0x3073d21505a42166,0x630727a505a42156,0x504e92166307217a,0x3013910d53013949,0x3d215620d3041396,0x219a604e92156048,0x3d53093d216604e9,0x956021d9f950421a,0xb163071c21630722,0xa530421b3d630724,0x16042139f9630218,0x953021ea504e921a,0x1504e92129630713,0x530139c3d53030d2,0x32129495630bb149,0x421d3d5021da695,0x30a041396]
set_option maxHeartbeats 0 in
theorem s12_I5x3 : LevelN true s12_T 5 s12_D5x3 := levelStep_fast (nl := 27) (nx := s12_X4) (decH s12_P5 68 [0x91814692b4692180,0x80616c91393b3b11,0x26b5b7a64b249902,0x910959ca0139120,0x10f97b0f90f90171,0x30a5b00a00ad912]) s12_cfg s12_I4 s12_N4 rfl (by decide +kernel)
def s12_D5x4 : List (List Nat) := decS s12_W 27 [0x41e3d5093041a16,0x4b9160930459563,0xf3d63021d9f96093,0xc63072104d630721,0x60721669630c921d,0xa0421f960938071,0x307218a607215696,0x804fb26093071da6,0x4215696042166963,0x4fb2560930799160,0x3071560930716630,0x218a609307129609,0x1d96093804596304,0x96ec30c921630a02,50598815]
set_option maxHeartbeats 0 in
theorem s12_I5x4 : LevelN true s12_T 5 s12_D5x4 := levelStep_fast (nl := 27) (nx := s12_X4) (decH s12_P5 35 [0xb137317b8b061351,0x5a4808da0c8baa44,0x1908376b141c32b]) s12_cfg s12_I4 s12_N4 rfl (by decide +kernel)
def s12_D5 : List (List Nat) := ((s12_D5x0 ++ s12_D5x1) ++ (s12_D5x2 ++ (s12_D5x3 ++ s12_D5x4)))
theorem s12_I5 : LevelN true s12_T 5 s12_D5 := (LevelN_append (LevelN_append s12_I5x0 s12_I5x1) (LevelN_append s12_I5x2 (LevelN_append s12_I5x3 s12_I5x4)))
def s12_X5 := toC16 s12_D5
set_option maxHeartbeats 0 in
theorem s12_N5 : 155 = s12_D5.length := by decide +kernel
def s12_P6 : List (List Nat) := [[0,2,3,6,1,4,8,11,5,7,10,16,18,17,9,19],[14,12,22,13,24,15,20,36,38,25,83,31,41,23,148,44],[30,118,39,89,26,199,43,107,29,28,51,191,75,78,131,79],[149,114,110,100,137,172,185,119,198,212,156,208,194,209,210,50],[53,87,62,154,70,155,71,142,143,65,73,184,66,146,61,147],[63,135,192,136,126,115,170,86,178,108,214,196,95,181,144,64],[127,68,128,123,177,81,171,93,162,122,84,189,69,168,103,153],[90,120,180,163,82,92,52,48,59,140,121,213,94,193,167,111],[112,139,188,134,215,141,49,130,145,138,175,74,187,97,54,206],[42,152,117,197,200,157,159,37,202,102,186,109,203,116,98,207],[204,205,77,76,133,179,106,166,67,60,40,183,164,165,129,91],[45,88,150,104,96,182,58,85,124,125,80,169,21,158,105,99],[161,151,160,113,201,176,173,101,174,190,195,211,132,72]]
def s12_D6x0 : List (List Nat) := decS s12_W 32 [0x459b921730459256,0x60d630459211b730,0x563042170d630421,0x21630421563042ba,0x663042167973042b,0x797304bb21630421,0x63042180d6304215,0x304219a63042190d,0x421b0d630421a0d6,0x9215730459216730,0x11b6304b92163045,0x21f9530c92153042,0x19b79630c0d21504,0x42160421faab6042,0x630421a11973d0d0,0x63042b2167304265,0x304bb215730c9216]
set_option maxHeartbeats 0 in
theorem s12_I6x0 : LevelN true s12_T 6 s12_D6x0 := levelStep_fast (nl := 155) (nx := s12_X5) (decH s12_P6 340 [0x2b29592984995d29,0x1082989c8caa3b79,0xdccc84929bcac8ba,0x101030090a910610,0x7929029029013090,0x4295094029029ec0,0x14bfc49149149290,0x915149516149149,0x509510d00d009501,0x9490509050620490,0x2912920d12912912,0x430d109151291291,0x49053038530805b,0x9104904950905061,0x24229015090c9102,0x5030424259242424,0xd40dba1293505350,0x4970d60d8594950,0xd493b80d8493b049,0x31a9b5d61a5da990,0x3090a91029101309,0x6ba0d064a1010290,0x4a14a104ac5d6202,0x197019710d0b0d61,0xd707075325925953,0x320d0d2701950c0,0x1f0de0d013403032,0x4b48959401d1c910,0x89594b5a4596b459,0x6904a16b0697bc91,0x5929d5d7b21d11d0,0xf5de5d45929]) s12_cfg s12_I5 s12_N5 rfl (by decide +kernel)
def s12_D6x1 : List (List Nat) := decS s12_W 32 [0x591ba63042129197,0x21660459213a6304,0x421573842156384,0x4215a9042153e0d,0x101d630426c16f0d,0xa2163011d2153042,0xb73042162c704594,0x6380cb2163042166,0x304221d1680421f9,0x3041395304216197,0x4219a19730421a16,0x1d216a9042119630,0x9ba6304217c63043,0xdb630aa425630411,0x2173042139630421,0x5730422956380894,0x30441d216304216b]
set_option maxHeartbeats 0 in
theorem s12_I6x1 : LevelN true s12_T 6 s12_D6x1 := levelStep_fast (nl := 155) (nx := s12_X5) (decH s12_P6 371 [0xd8988b41d31d0808,0x19c8717317808006,0x99b25951d259dcbc,0x1975909425928925,0x319731d81d71d61d,0x20252700d2725305,0x3530537019701907,0xac1317131318c831,0x19219219242424cc,0xc991d016d420202,0x25ca01905062a1d,0x92c1db1d07074202,0x1489464160d1d201,0x170464640945464,0xabc9171f1d61de1d,0x46d139036d26d108,0x2d1414808041056d,0x9239e1d239212d00,0x92525939262521a3,0x42d32dc9022d3920,0x7371732de0d152d0,0x15416142159762d1,0x9149181414109154,0x101a10991aa8310,0x7947947940101017,0x16a1da6a1479472d,0x2d16ada1509166d4,0xa16a1da1da1672d8,0x3913916151391396,0xa2d92d1391395091,0xd3bb139139139139,0xac2d00930db2d502,0x2195b076d4cb04a,0x109150101]) s12_cfg s12_I5 s12_N5 rfl (by decide +kernel)
def s12_D6x2 : List (List Nat) := decS s12_W 32 [0x421da6089421ab6,0x48c2163042151d63,0x4215730aa4216730,0x1d963042129630aa,0x7973042119573802,0x3042161d63042129,0x3021649638021496,0x3807216302129496,0x3071d4216075a215,0x8041396380421197,0x4119630894212973,0x397304281d1633c0,0x96380aa426380421,0x2160a04215380422,0x2163804592630994,0x9738042ba6391d04,0x38042163804217]
set_option maxHeartbeats 0 in
theorem s12_I6x2 : LevelN true s12_T 6 s12_D6x2 := levelStep_fast (nl := 155) (nx := s12_X5) (decH s12_P6 398 [0x6d4868f987050570,0xd2df968f985d2d88,0x20202020e2d6e2d6,0x99ec099099202020,0xd79f2d00903010a9,0x2020202080690f2,0x3d07a02a92420992,0xd43d33d23d13d010,0x8453d81daa039d1,0x6d45439430535b08,0x5a2d43949949b399,0x6949b6da6d694194,0x8a49b5195998a494,0x5498a994990aab49,0x23928b99db48a519,0x239fb92d239239eb,0x3d63272322926c6d,0x6966963636373d26,0x6961891896968484,0xd292050956696696,0x731c91294083d71,0xd013da1d20239242,0x80808c1db3da3d93,0x2020507010171010,0x3942023924205250,0xdd94d9b1dc3d1c90,0xd4d94d94d94d9482,0x95305342890204d6,0x7d59f6de6d2596e,0xe9d3d14e96e9217d,0x95d3d56e96e96e96,0x80d8d98390c83983,0x91a0390390829839,0x390090306010a90a,0x12d3e3d0390390d9,0x908942020209f3d5,0x9050620521a0108,0]) s12_cfg s12_I5 s12_N5 rfl (by decide +kernel)
def s12_D6x3 : List (List Nat) := decS s12_W 32 [0x9c042160b04219b6,0x1d42163a1d042163,0x629630216c1d630b,0x1670b30421673421,0x573804eb16308942,0xb3042157d1d30421,0x8042663089421570,0xe1d4216342129563,0x9421630f1d421630,0xd95304216fa75c08,0x9495307992163021,0x2d63042102d63011,0x21504e9215304211,0x721563072166044a,0x421fa5705a421530,0x2122d630721da630,0x4213a5304]
set_option maxHeartbeats 0 in
theorem s12_I6x3 : LevelN true s12_T 6 s12_D6x3 := levelStep_fast (nl := 155) (nx := s12_X5) (decH s12_P6 322 [0x32304d23207d0d20,0xa91a103232592092,0x90a600a009030610,0xd60690090500a108,0x90519037dc906927,0x9509b0d14d58a208,0x39420202bb004d50,0x50703003d91d21a0,0xa0d40fc4e3d224d,0xb20251d0bb4ebc2d,0x570197019708080d,0x47d685224d34d050,0xa17a107a80807a10,0xd57d21cf3d0b2d17,0xd644d97d87d77d67,0xd56ea64d54de9654,0xd1b984d74dea6574,0xb94d362d73752d01,0xa08080373738b4a,0x747040a600a08080,0x1d53d83df1d53704,0x60d840dfa1fa3534,0xb1c49295a1fa1fa3,0x3732c7db7da7d627,0x63d492c69495aeb2,0x373d7d23c295aa4d,0x294c429cb25a7929,0x3d4d2c4d53b4d73d,0x4df7de7d2f9214d5,0xd2f9f4d2f92f923e,0x1901902015de4d05,0x850d0b10b7192190,0x10b10b770d]) s12_cfg s12_I5 s12_N5 rfl (by decide +kernel)
def s12_D6x4 : List (List Nat) := decS s12_W 32 [0x7212963042132d6,0xa0421604e9211963,0x14c7963021495680,0x411960721695042,0x1297304216ca7093,0x9163041ac5093042,0xa7380428b6093045,0x930421673042129c,0xd042160930421570,0x4216352d04216342,0x1730c942167362d0,0x6307213b6380a042,0x530428b56307216a,0x730421ac6042172d,0x3074216730421ca5,0x304213b630742157,0x304bc15304216a6]
set_option maxHeartbeats 0 in
theorem s12_I6x4 : LevelN true s12_T 6 s12_D6x4 := levelStep_fast (nl := 155) (nx := s12_X5) (decH s12_P6 355 [0x9924604509489104,0x995c299cb2372492,0x1313109342df0d12,0x3d0303420202394d,0x9ca033d2052a3dc,0x294519420d294494,0x31934d019db4294,0x4d15d676731925d3,0x122d84d6767b4d2a,0x1351757373131313,0xb2ab96b90205c313,0x91b6c0b96b91b6c1,0xd12b0c306c01b6b,0x4d904035d7313139,0x312c313513180805,0x708d0704c2b31309,0x894607070601940,0x303430090560601,0x923d593d36926943,0x27233c1c29a2ca00,0xc244d9a45d29a29a,0x5d63736ea7c18d3,0x457946ea55d7c67c,0x19619747947965d,0x912a01b910816197,0x2ab9161b912a1050,0x57571b912a12a101,0x5dc4d6928d259692,0xdd4d438d794a9797,0xa202020262020285,0x4146050946489509,0x25d53053]) s12_cfg s12_I5 s12_N5 rfl (by decide +kernel)
def s12_D6x5 : List (List Nat) := decS s12_W 14 [0x5304cc15304fb216,0x7380421ca7093071,0xb3042167304216dc,0x421570938042177,0x92d63042182d67b3,0x9730421a2d630421,0x670421695380421f,0xec30421]
set_option maxHeartbeats 0 in
theorem s12_I6x5 : LevelN true s12_T 6 s12_D6x5 := levelStep_fast (nl := 155) (nx := s12_X5) (decH s12_P6 138 [0x5d35dba13a13a13a,0x148d3a13a13a1616,0xd530531ba1091514,0xc4cfb2cf4d145dc0,0x319319355d164d35,0x9521d75151757519,0x931513fb0c52525,0x6202079579579313,0x5050302692020202,0x7070190619070350,0x670ca43d19b3d750,0x1d6196785d275d19,5607825]) s12_cfg s12_I5 s12_N5 rfl (by decide +kernel)
def s12_D6 : List (List Nat) := ((s12_D6x0 ++ (s12_D6x1 ++ s12_D6x2)) ++ (s12_D6x3 ++ (s12_D6x4 ++ s12_D6x5)))
theorem s12_I6 : LevelN true s12_T 6 s12_D6 := (LevelN_append (LevelN_append s12_I6x0 (LevelN_append s12_I6x1 s12_I6x2)) (LevelN_append s12_I6x3 (LevelN_append s12_I6x4 s12_I6x5)))
def s12_X6 := toC16 s12_D6
set_option maxHeartbeats 0 in
theorem s12_N6 : 174 = s12_D6.length := by decide +kernel
def s12_P7 : List (List Nat) := [[4,8,0,6,10,2,11,3,13,1,12,7,16,24,25,17],[19,43,47,26,89,162,97,5,145,94,44,149,22,18,31,64],[65,116,159,41,67,131,78,129,96,169,163,174,216,182,137,110],[203,197,105,226,106,164,69,70,156,79,61,66,130,118,212,170],[122,167,185,217,183,193,133,204,215,228,123,168,72,148,117,142],[93,177,196,152,200,154,155,134,85,194,190,138,198,202,144,201],[139,136,227,224,121,125,173,86,223,157,90,68,208,91,82,161],[234,225,92,71,166,98,119,141,189,109,76,115,88,112,113,75],[114,99,191,180,62,80,63,81,104,181,95,188,153,128,101,102],[124,165,147,120,143,111,107,132,175,209,192,150,232,108,83,158],[77,87,73,210,186,176,211,140,195,171,179,74,127,218,126,151],[219,184,233,146,230,220,103,221,206,160,222,84,207,135,9,205],[172,229,178,214,199,100,213,231,187]]
def s12_D7 : List (List Nat) := decS s12_W 27 [0x1630421563042166,0xb6304212c630aa42,0x1630421196304216,0x9630421ba6304592,0x1630421296304217,0xfa63089421638042,0x2149530721530421,0xc042160b30421630,0x4214c6307421633,0xb304216093042163,0x4219b6304218b67,0xd0421630421ab63,0x421ca65c30421635,48]
set_option maxHeartbeats 0 in
theorem s12_I7 : LevelN true s12_T 7 s12_D7 := levelStep_fast (nl := 174) (nx := s12_X6) (decH s12_P7 855 [0x6a222d12d69bab92,0x252d142d32d79269,0x72d0cac92862d791,0xa269da2082d29229,0x2b1bc9b90bfa279e,0x96b2695b794b3b69,0xbbab799b2798b7b6,0x2d92d39ebb9db2cb,0x109109009397a09a,0x929b2d0fbd909009,0x2c21c0c390c2d290,0xb92095c24c3c0939,0xbcac099c8c7c6cd9,0xec39dc0939cc0939,0x30d20d10d00d09fc,0x40de9ea818189589,0xd2d1891810404c3c,0xd181815489589589,0x3d10401410f2de2,0x990141419923d13d,0x104070979b181995,0x818154995995998,0x7bb4343434343404,0xa43d33d6a543410d,0x1549519f963d53d8,0x83d73d6351949515,0x954950d19a3d93d3,0x1936370ddc60d6b4,0x954990df91980d49,0x5a90a19363565354,0x3631c0ca0de9daa9,0x951515a95b0d0a19,0xe3dd3d9a5c3db3da,0x4d14d6504df3d38a,0x36356535a95a9352,0xa21a512151a20a19,0xa1936344d7a34d6,0xd19362cc0d21a52,0x54d62623563521a5,0xd30dd0ddb460464d,0xafb2a701d46f0de0,0x175973a28a774d23,0x729207ebc9259717,0xc6c2ac9272720229,0xa21d5911d7597277,0x75941d31d3a70d23,0x7e0d251d75975972,0xa261d40d7c0d2a0d,0x4a7272aca2ad90bf,0xa60d24a81d0971d7,0x4d94d4a9a71984d4,0x9a1d91dc4db4da,0xf4de4d1707178d4d,0xdb1dd9ba2709709,0x5d29725d015d05dd,0x5d65d030755d45d3,0x3c1d51d20db1dcb7,0x5d85d0329d1d3290,0x190e1d39ce92b039,0x1dbc71d4bb5d1a5d,0x1c5df1d198193631,0x83631f5d6e5d3d5d,0x21dcc81d5b19819,0xe91b4604080d1904,0x916d06d46002d68c,0x6d7a9a26d2095091,0x9109809f9f919363,0x9309609360910980,0xd46d181811930960,0x198119040ac73b56,0xd66d181818181194,0xd040196d4186d076,0x8d6d019c6d3b6da6,0xd301d0302030290,0x434331dec91d7b4b,0x10634343490d3f1d,0x6010606000d7ab0,0x1407df6d1aae6d1,0x81045c61d281aa52,0x29324201804052aa,0x37d3827d031917d3,0xf0d002d3257d047d,0x4e1d624677d67d46,0x7d187d2815a52c1d,0x11915a525a810429,0x208181545ab7da7d,0x2461d7d41c7d0124,0x6060d1d4f7de7d6,0x41dfca1d8b060606,1542]) s12_cfg s12_I6 s12_N6 rfl (by decide +kernel)
def s12_X7 := toC16 s12_D7
set_option maxHeartbeats 0 in
theorem s12_N7 : 27 = s12_D7.length := by decide +kernel
def s12_P8 : List (List Nat) := [[12,13,67,68,63,82,61,71,62,70,83,76,84,73,78,74],[75,77,66,80,87,85,64,81,65,72,86,69,79]]
def s12_D8 : List (List Nat) := decS s12_W 1 [3162645]
set_option maxHeartbeats 0 in
theorem s12_I8 : LevelN true s12_T 8 s12_D8 := levelStep_fast (nl := 27) (nx := s12_X7) (decH s12_P8 33 [0x9291909876541320,0x9989079106959493,0xa0af9e9d9c91b9a9,238241]) s12_cfg s12_I7 s12_N7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 9 := lowSearch s12_B s12_I8 (by decide +kernel)
def s13_T : Nat := 0x18a018a018a018a
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s13_y0 : SliceProp true s13_R s13_T (0x3333333333333333,4,[0,3,2],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y1 : SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
theorem s13_Y : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_y0,s13_y1,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,7,8],[0,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Y (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,128,256]
def s13_QM : List Nat := [1,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 4095 4 12 4096 0x1001001001 0xffffffffffff s13_PM s13_QM (toC16 s13_t.cuts) (toC16 (s13_t.kws.map mkKwM)) := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaa00aa00aa00aa,0x5500550055005500,0xaa00aa00aa00aa00,0xffaaffaaffaaffaa,0xeecceecceecceecc,0xf0a0f0a0f0a0f0a,0x3322332233223322,0xfaf0faf0faf0faf0]]
def s13_P3 : List (List Nat) := []
def s13_D3 : List (List Nat) := decS s13_W 5 [0x3019412009413804,0x129204325441]
set_option maxHeartbeats 0 in
theorem s13_I3 : LevelN true s13_T 3 s13_D3 := levelStep_fast (nl := 0) (nx := []) (decH s13_P3 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_X3 := toC16 s13_D3
set_option maxHeartbeats 0 in
theorem s13_N3 : 5 = s13_D3.length := by decide +kernel
def s13_P4 : List (List Nat) := [[0,1,5,2,6,4,3]]
def s13_D4 : List (List Nat) := decS s13_W 4 [0x3205132045132065,0x13205571]
set_option maxHeartbeats 0 in
theorem s13_I4 : LevelN true s13_T 4 s13_D4 := levelStep_fast (nl := 5) (nx := s13_X3) (decH s13_P4 10 [0x2615021403]) s13_cfg s13_I3 s13_N3 rfl (by decide +kernel)
def s13_X4 := toC16 s13_D4
set_option maxHeartbeats 0 in
theorem s13_N4 : 4 = s13_D4.length := by decide +kernel
def s13_P5 : List (List Nat) := [[0,1,2,4,3,5]]
def s13_D5 : List (List Nat) := decS s13_W 1 [78340]
set_option maxHeartbeats 0 in
theorem s13_I5 : LevelN true s13_T 5 s13_D5 := levelStep_fast (nl := 4) (nx := s13_X4) (decH s13_P5 8 [0x10543210]) s13_cfg s13_I4 s13_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_I5 (by decide +kernel)
def s14_T : Nat := 0x6000600060006
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s14_y0 : SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
theorem s14_Y : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_y0,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Y (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4]
def s14_QM : List Nat := [1,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 16383 2 14 16384 16385 0xfffffff s14_PM s14_QM (toC16 s14_t.cuts) (toC16 (s14_t.kws.map mkKwM)) := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P4 : List (List Nat) := [[0]]
def s14_D4 : List (List Nat) := decS s14_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := levelStep_fast (nl := 0) (nx := []) (decH s14_P4 1 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_I4 (by decide +kernel)
def s15_T : Nat := 0x3808c0003808c
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,2,10),(4,0,16)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0x5555555555555555,5,[1,4,2,3],false),(0x505050505050505,4,[1,4,3],false),(0xa0a0a0a0a0a0a0a,4,[1,4,3],false),(0xaa00aa00aa00aa,4,[1,2,4],false),(0xcccc0000cccc,3,[3,2,0],true)]
set_option maxHeartbeats 0 in
theorem s15_y0 : SliceProp true s15_R s15_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_y1 : SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_y2 : SliceProp true s15_R s15_T (0x5555555555555555,5,[1,4,2,3],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_y3 : SliceProp true s15_R s15_T (0x505050505050505,4,[1,4,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_y4 : SliceProp true s15_R s15_T (0xa0a0a0a0a0a0a0a,4,[1,4,3],false) := mkSlice (w := 1) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_y5 : SliceProp true s15_R s15_T (0xaa00aa00aa00aa,4,[1,2,4],false) := mkSlice (w := 1) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_y6 : SliceProp true s15_R s15_T (0xcccc0000cccc,3,[3,2,0],true) := mkSlice (w := 2) s15_B s5_B s5_L (by decide +kernel)
theorem s15_Y : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_y0,s15_y1,s15_y2,s15_y3,s15_y4,s15_y5,s15_y6,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(6,[]),(3,[]),(2,[]),(0,[]),(5,[]),(1,[]),(0,[(2,1,2)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(1,1,3),(2,4,2)]),(1,[(1,0,3),(2,4,1)]),(0,[(0,1,3),(1,4,2)]),(1,[(0,0,3),(1,4,1)]),(0,[(1,1,2)]),(2,[(1,2,3),(1,0,4)]),(5,[(0,1,2)]),(5,[(3,0,1)]),(2,[(1,2,3),(2,1,4)]),(0,[(3,1,3)]),(1,[(1,0,3),(2,4,2)]),(0,[(2,1,3)]),(1,[(2,0,3)]),(0,[(2,1,3),(3,1,3)]),(1,[(2,0,3),(3,0,3)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(4,[(2,1,2)]),(3,[(1,1,2)]),(0,[(0,0,1)]),(0,[(0,0,1),(1,4,3)]),(3,[(2,1,2)]),(0,[(1,1,3)]),(0,[(0,0,2)]),(0,[(0,1,3)]),(1,[(0,0,3),(1,4,2)]),(0,[(0,0,2),(3,4,1)]),(1,[(0,0,3)]),(4,[(1,0,2)]),(0,[(0,0,2),(1,4,3)]),(0,[(2,0,3)]),(0,[(2,0,3),(3,4,1)]),(0,[(3,2,3),(3,0,2)]),(2,[(1,2,3),(1,1,4)]),(0,[(0,2,3),(1,4,1),(3,0,2)]),(0,[(3,1,2),(3,4,3),(3,0,2)]),(2,[(1,2,3),(2,0,4)]),(0,[(1,1,2),(3,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,7,15,16,17],[0,1,4,5,6,8,9,10,11,12,13,14,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Y (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,128,32768,65536,131072]
def s15_QM : List Nat := [1,2,16,32,64,256,512,1024,2048,4096,8192,16384,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 50 50 67108863 6 26 67108864 0x400000100000040000010000004000001 0xfffffffffffffffffffffffffffffffffffffff s15_PM s15_QM (toC16 s15_t.cuts) (toC16 (s15_t.kws.map mkKwM)) := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xcccccccccccccccc,0xffff0000ffff0000,0xfff0fff0fff0fff0,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xa0a0a0a0a0a0a0a0,0xcccc0000cccc,0xc0c0c0c0c0c0c0c,0xfffff0f0fffff0f0,0x4c4c4c4c4c4c4c4c,0xffffa0a0ffffa0a0,0xffffccccffffcccc,0xcccc0000cccc0000,0x3333000033330000,0xfcfcf0f0fcfcf0f0],[0xf0f0c0c0f0f0c0c,0xfff00000fff00000,0x3330333033303330,0xf3f3f0f0f3f3f0f0,0xfff00000fff0,0xccc0ccc0ccc0ccc0,0xf000c000f000c,0xffff3330ffff3330,0xfffcfff0fffcfff0,0xfff0ccc0fff0ccc0,0xb3b3a0a0b3b3a0a0,0xccccc000ccccc,0x3330fff03330fff0,0xfffffff0fffffff0,0xccccc0c0ccccc0c0,0xc0c00000c0c],[0xfffcfffcfffcfffc,0xffccff00ffccff00,0xf0000000f0000,0xffff0c0cffff0c0c,0xc000c000c000c,0xff00cc00ff00cc,0xcccf0000cccf0000,0x5f5f4c4c5f5f4c4c,0xfffcccccfffccccc,0x4c4c00004c4c,0xcccc8080cccc8080,0xffff4c4cffff4c4c,0xa0a0a2a2a0a0a2a2,0xececa0a0ececa0a0,0xa8a8a0a0a8a8a0a0,0xfcfcfcfcfcfcfcfc],[0xaaaa0000aaaa,0xf0f00000f0f0000,0x8888888888888888,0xcccc4444cccc4444,0xffff8888ffff8888,0xf0c0f000f0c0f00,0xffccffc0ffccffc0,0xff000c00ff000c,0xf0fff0fcf0fff0fc,0x5f5f5f505f5f5f50,0x5f5c5f5c5f5c5f5c,0xa0afa0a0a0afa0a0,0xa0aca0aca0aca0ac]]
def s15_P2 : List (List Nat) := []
def s15_D2 : List (List Nat) := decS s15_W 5 [0x3a3e9219310a193,0x21a732922a329]
set_option maxHeartbeats 0 in
theorem s15_I2 : LevelN true s15_T 2 s15_D2 := levelStep_fast (nl := 0) (nx := []) (decH s15_P2 0 []) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_X2 := toC16 s15_D2
set_option maxHeartbeats 0 in
theorem s15_N2 : 5 = s15_D2.length := by decide +kernel
def s15_P3 : List (List Nat) := [[54,52,53,51,50,5,17,46,47,18,15,16]]
def s15_D3x0 : List (List Nat) := decS s15_W 32 [0xc4121974106d94,0x841201b41200b412,0x9204942a9374e923,0x26410a3842920742,0x9232a412c91941fa,0x94120ea409033a40,0x201c42da0642920b,0x942928904541a741,0x3bd94e9206412199,0xb41202c41f906410,0x63a4124b041f905,0x2a41201a410a0641,0x3912194126]
set_option maxHeartbeats 0 in
theorem s15_I3x0 : LevelN true s15_T 3 s15_D3x0 := levelStep_fast (nl := 5) (nx := s15_X2) (decH s15_P3 16 [0x413319092087165,66]) s15_cfg s15_I2 s15_N2 rfl (by decide +kernel)
def s15_D3x1 : List (List Nat) := decS s15_W 3 [0x3c42659742b1204,18]
set_option maxHeartbeats 0 in
theorem s15_I3x1 : LevelN true s15_T 3 s15_D3x1 := levelStep_fast (nl := 5) (nx := s15_X2) (decH s15_P3 2 [41]) s15_cfg s15_I2 s15_N2 rfl (by decide +kernel)
def s15_D3 : List (List Nat) := (s15_D3x0 ++ s15_D3x1)
theorem s15_I3 : LevelN true s15_T 3 s15_D3 := (LevelN_append s15_I3x0 s15_I3x1)
def s15_X3 := toC16 s15_D3
set_option maxHeartbeats 0 in
theorem s15_N3 : 35 = s15_D3.length := by decide +kernel
def s15_P4 : List (List Nat) := [[2,5,0,50,83,53,73,56,81,51,57,58,66,79,64,63],[71,70,69,60,80,78,82,61,54,55,65,59,62,68,75,76],[77,72,45,52,17,16,15,49,67,74,44,18,29,84,48,40]]
def s15_D4x0 : List (List Nat) := decS s15_W 32 [0x9512036a50920375,0x3d9524da03512037,0x540ea51206595140,0x51205a355a943751,0x9354a120651406ca,0x9065120699509204,0xc938509203b95128,0x15067951fa243512,0x6515419753912065,0x1941403cb517a20,0x95404951db403512,0xb512387529540752,0x540515401b515400,0x291204e9240352b1]
set_option maxHeartbeats 0 in
theorem s15_I4x0 : LevelN true s15_T 4 s15_D4x0 := levelStep_fast (nl := 35) (nx := s15_X3) (decH s15_P4 60 [0xaa9a37594493390,0xca21ba8939792169,0x3c95983a90b9a999,0x9e95d912faeada09,0x9d9f950291920988,0x211a995f929190a7]) s15_cfg s15_I3 s15_N3 rfl (by decide +kernel)
def s15_D4x1 : List (List Nat) := decS s15_W 29 [0x951f9403512069a5,0x903510a40351206b,0x659750928903512a,0x2690351f96903554,0x1204965391541951,0x51503b79515401a5,0x5b515690651544b0,0x2385120c96515690,0x2432a5aa12035391,0x518a40651403eb51,0xd9512399851206ba,0x403514033a510379,0x12067524359751fb]
set_option maxHeartbeats 0 in
theorem s15_I4x1 : LevelN true s15_T 4 s15_D4x1 := levelStep_fast (nl := 35) (nx := s15_X3) (decH s15_P4 48 [0x702ac91a162b1b0b,0x6196a805a44a3b3a,0xe915a66a8a494a7a,0xa06b5b4b63ab92a0,0x42909547697a8a0]) s15_cfg s15_I3 s15_N3 rfl (by decide +kernel)
def s15_D4 : List (List Nat) := (s15_D4x0 ++ s15_D4x1)
theorem s15_I4 : LevelN true s15_T 4 s15_D4 := (LevelN_append s15_I4x0 s15_I4x1)
def s15_X4 := toC16 s15_D4
set_option maxHeartbeats 0 in
theorem s15_N4 : 61 = s15_D4.length := by decide +kernel
def s15_P5 : List (List Nat) := [[2,0,1,4,3,51,77,88,109,13,99,76,55,11,10,54],[61,68,5,6,50,83,92,110,91,69,72,57,23,12,100,65],[105,60,30,63,87,86,67,52,59,58,27,70,103,62,81,98],[104,84,82,33,74,96,90,64,28,75,79,38,43,24,97,89],[9,66,101,56,73,85,7,37,71,93,80,53,8,95,102,94],[106,107,14,32,108,20,78,41]]
def s15_D5x0 : List (List Nat) := decS s15_W 32 [0x751540ab51540195,0x385156903554359,0xa124036154387612,0x2403596128940364,0x5404936154037961,0x405a363915406609,0x5403763912403615,0xa24036154036a609,0x540659618a403517,0xa612064124039961,0x3615404966124039,0x361569403615a940,0x351503795aa1540,0x493612403b960912,0x540512403ba61240,2993]
set_option maxHeartbeats 0 in
theorem s15_I5x0 : LevelN true s15_T 5 s15_D5x0 := levelStep_fast (nl := 61) (nx := s15_X4) (decH s15_P5 200 [0xc0201a2c0af961c1,0x95c23a84c73a2a23,0x1055a30104a6c20,0xa8a29229197a6a01,0x139c8c01aa7c9a19,0xa6959449839ca0ba,0x89acf979059ea49d,0x90b3bc2a94fa99da,0x9b92069ccea19108,0xc3b2dc1b12b1b54a,0x301397400dfcc92e,0x1991a7a4b20d10d0,0xe989d94b7b2b6b5b,0xb30dab9b8b8aaa39,0xd9993bcbbb40dab9,0xadb09409cbca2a14,0xd4950d325a4a9c94,0x79101010270d5960,0xb8b3103ebba50bb9,0xb17980dc9dbd901e,0x2a0d2027bfb90df]) s15_cfg s15_I4 s15_N4 rfl (by decide +kernel)
def s15_D5x1 : List (List Nat) := decS s15_W 6 [0x512403761240c936,0x38615406761403ca,0x291540539154]
set_option maxHeartbeats 0 in
theorem s15_I5x1 : LevelN true s15_T 5 s15_D5x1 := levelStep_fast (nl := 61) (nx := s15_X4) (decH s15_P5 33 [0x9829e95106a36b10,0xa642c0dfa269b0db,0xd0d0cbb190e970c0,22798550]) s15_cfg s15_I4 s15_N4 rfl (by decide +kernel)
def s15_D5 : List (List Nat) := (s15_D5x0 ++ s15_D5x1)
theorem s15_I5 : LevelN true s15_T 5 s15_D5 := (LevelN_append s15_I5x0 s15_I5x1)
def s15_X5 := toC16 s15_D5
set_option maxHeartbeats 0 in
theorem s15_N5 : 38 = s15_D5.length := by decide +kernel
def s15_P6 : List (List Nat) := [[1,0,2,3,21,35,25,34,65,22,36,26,72,61,85,68],[70,6,42,86,63,54,79,83,58,77,7,55,52,64,60,8],[31,39,19,14,50,87,51,9,59,76,84,82,66,80,69,4],[57,56,78,71,75,62,81,74,53,67,73]]
def s15_D6 : List (List Nat) := decS s15_W 12 [0xb5154065156b4036,0x36154038b615407,0x4038612403539154,0x9154036154037615,0x1540493615409b50,0x15403596]
set_option maxHeartbeats 0 in
theorem s15_I6 : LevelN true s15_T 6 s15_D6 := levelStep_fast (nl := 38) (nx := s15_X5) (decH s15_P6 202 [0x101010102010201,0x95949395caba10aa,0x99289da25179516,0x10ea01021010992,0x603060649010102,0x70bfa01017b907a9,0x3b2bc921279121b0,0xa26bf9e9b9d95b4b,0xb01a021ab9b8b7b0,0x2c91a2aa9202128b,0x9590480100903090,0x2404a4e93a042a00,0xa6a28cb4a5a0121,0x7a207adb28926a02,0x1fbeb08a390308a0,0x1905a19d900c190,0x6909a011c0329029,0x9af93a029]) s15_cfg s15_I5 s15_N5 rfl (by decide +kernel)
def s15_X6 := toC16 s15_D6
set_option maxHeartbeats 0 in
theorem s15_N6 : 12 = s15_D6.length := by decide +kernel
def s15_P7 : List (List Nat) := [[0,4,6,59,51,52,50,56,60,54,57,61,55,58,53]]
def s15_D7 : List (List Nat) := decS s15_W 1 [1392693]
set_option maxHeartbeats 0 in
theorem s15_I7 : LevelN true s15_T 7 s15_D7 := levelStep_fast (nl := 12) (nx := s15_X6) (decH s15_P7 17 [0x9291909817605432,22628611]) s15_cfg s15_I6 s15_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_I7 (by decide +kernel)
def s16_T : Nat := 0x88fa88fa88fa88fa
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Y (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s16_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff s16_PM s16_QM (toC16 s16_t.cuts) (toC16 (s16_t.kws.map mkKwM)) := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P3 : List (List Nat) := []
def s16_D3 : List (List Nat) := decS s16_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s16_I3 : LevelN true s16_T 3 s16_D3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P3 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_I3 (by decide +kernel)
def s17_T : Nat := 0x8a808a808a808a8
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := []
theorem s17_Y : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Y (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32,128,2048]
def s17_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s17_PM s17_QM (toC16 s17_t.cuts) (toC16 (s17_t.kws.map mkKwM)) := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s17_P3 : List (List Nat) := []
def s17_D3 : List (List Nat) := decS s17_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s17_I3 : LevelN true s17_T 3 s17_D3 := levelStep_fast (nl := 0) (nx := []) (decH s17_P3 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_I3 (by decide +kernel)
def s18_T : Nat := 0xa8bca8bca8bca8bc
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s18_y0 : SliceProp true s18_R s18_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
theorem s18_Y : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨s18_y0,by simp⟩
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,4,5,7,11,13,15],[0,1,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Y (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,16,32,128,2048,8192,32768]
def s18_QM : List Nat := [1,2,64,256,512,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s18_PM s18_QM (toC16 s18_t.cuts) (toC16 (s18_t.kws.map mkKwM)) := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P4 : List (List Nat) := [[0]]
def s18_D4 : List (List Nat) := decS s18_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s18_I4 : LevelN true s18_T 4 s18_D4 := levelStep_fast (nl := 0) (nx := []) (decH s18_P4 1 [0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_I4 (by decide +kernel)
def s19_T : Nat := 0xaafcaafcaafcaafc
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s19_y0 : SliceProp true s19_R s19_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
theorem s19_Y : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_y0,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Y (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s19_QM : List Nat := [1,2,256,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s19_PM s19_QM (toC16 s19_t.cuts) (toC16 (s19_t.kws.map mkKwM)) := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P3 : List (List Nat) := [[0]]
def s19_D3 : List (List Nat) := decS s19_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s19_I3 : LevelN true s19_T 3 s19_D3 := levelStep_fast (nl := 0) (nx := []) (decH s19_P3 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_I3 (by decide +kernel)
def s20_T : Nat := 0x18acd8a018acd8a
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,10,26)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x3333000033330000,4,[0,3,2],false),(0x5555555555555555,4,[3,1,2,4],false),(0xaaaaaaaaaaaaaaaa,4,[3,4,2,1],true),(0xf0f0f0f0f0f0f0f0,4,[1,0,3,4],false),(0xffff0000ffff,5,[1,0,3,2],false),(0xff00ff00ff00ff00,4,[4,0,2,1],true),(0x333300003333,4,[0,3,2],false),(0x5500550055005500,3,[4,2,1],true),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem s20_y0 : SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y1 : SliceProp true s20_R s20_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y2 : SliceProp true s20_R s20_T (0x3333000033330000,4,[0,3,2],false) := mkSlice (w := 16) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y3 : SliceProp true s20_R s20_T (0x5555555555555555,4,[3,1,2,4],false) := mkSlice (w := 0) s20_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y4 : SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,4,[3,4,2,1],true) := mkSlice (w := 1) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y5 : SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,4,[1,0,3,4],false) := mkSlice (w := 4) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y6 : SliceProp true s20_R s20_T (0xffff0000ffff,5,[1,0,3,2],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y7 : SliceProp true s20_R s20_T (0xff00ff00ff00ff00,4,[4,0,2,1],true) := mkSlice (w := 8) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y8 : SliceProp true s20_R s20_T (0x333300003333,4,[0,3,2],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y9 : SliceProp true s20_R s20_T (0x5500550055005500,3,[4,2,1],true) := mkSlice (w := 8) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y10 : SliceProp true s20_R s20_T (0xc0c0c0c0c0c0c0c0,3,[0,3,4],false) := mkSlice (w := 6) s20_B s5_B s5_L (by decide +kernel)
theorem s20_Y : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨s20_y0,s20_y1,s20_y2,s20_y3,s20_y4,s20_y5,s20_y6,s20_y7,s20_y8,s20_y9,s20_y10,by simp⟩
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(4,[]),(8,[]),(10,[]),(7,[]),(9,[]),(6,[]),(5,[]),(0,[]),(1,[]),(0,[(0,1,3)]),(0,[(0,0,2)]),(1,[(0,0,3)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(1,[(1,0,3)]),(0,[(2,0,2)]),(1,[(2,0,3)]),(0,[(3,0,2)]),(1,[(3,0,3)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(0,2,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,7,8,10,11,14,15,17,19,23,24],[0,2,4,5,6,9,12,13,16,18,20,21,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Y (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,128,256,1024,2048,16384,32768,131072,524288,8388608,16777216]
def s20_QM : List Nat := [1,4,16,32,64,512,4096,8192,65536,262144,1048576,2097152,4194304,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 24 24 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s20_PM s20_QM (toC16 s20_t.cuts) (toC16 (s20_t.kws.map mkKwM)) := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xaa00aa00aa00aa,0xcccc0000cccc0000,0xaa00aa00aa00aa00,0xffaaffaaffaaffaa,0x5500550055005500,0x3300ff003300ff00,0xeeeeeeeeeeeeeeee,0x3300330033003300,0x2222222222222222,0xff000000ff000000],[0xffccffccffccffcc,0xfc00fc00fc00fc00,0x5454545454545454,0xee00ee00ee00ee00,0xfaf0faf0faf0faf0,0x3322332233223322,0xf0a0f0a0f0a0f0a,0xa8a8a8a8a8a8a8a8,0xfc00fc00fc00fc,0xccee00aaccee00aa,0x3322ffaa3322ffaa,0xfeaafeaafeaafeaa,0x2aa02aa02aa02aa,0x54fc54fc54fc54fc,0xfca8fca8fca8fca8]]
def s20_P4 : List (List Nat) := []
def s20_D4 : List (List Nat) := decS s20_W 8 [0xa54022965140a025,0x3a5312a50514021,0x2829531024a5315,0x315a0254]
set_option maxHeartbeats 0 in
theorem s20_I4 : LevelN true s20_T 4 s20_D4 := levelStep_fast (nl := 0) (nx := []) (decH s20_P4 0 []) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_X4 := toC16 s20_D4
set_option maxHeartbeats 0 in
theorem s20_N4 : 8 = s20_D4.length := by decide +kernel
def s20_P5 : List (List Nat) := [[4,0,3,6,7,30,25,11,27,28,21,2,8,9,31,29],[26,24]]
def s20_D5 : List (List Nat) := decS s20_W 18 [0x3158902631439066,0x314a902631502996,0x263142c9531b9025,0x8631502196309150,0x2d95315026631502,0x2f9631502e96310,0x1407261402295315,0x1407266140728609,0x14072196]
set_option maxHeartbeats 0 in
theorem s20_I5 : LevelN true s20_T 5 s20_D5 := levelStep_fast (nl := 8) (nx := s20_X4) (decH s20_P5 39 [0x3144939291219098,0x216901259013030,0x6489570707965213]) s20_cfg s20_I4 s20_N4 rfl (by decide +kernel)
def s20_X5 := toC16 s20_D5
set_option maxHeartbeats 0 in
theorem s20_N5 : 18 = s20_D5.length := by decide +kernel
def s20_P6 : List (List Nat) := [[6,0,3,4,2,1,5,17,18,15,16,8,12,13,32,39],[7,24,33,40,11,38,41,30,31,9,23,19,20,28,37,29],[34,35,26,25,36,22,14,27,10]]
def s20_D6 : List (List Nat) := decS s20_W 11 [0x2531402663140286,0x5025309140261407,0x4390263140249631,0x6940253140259631,0x7914026314021961,3]
set_option maxHeartbeats 0 in
theorem s20_I6 : LevelN true s20_T 6 s20_D6 := levelStep_fast (nl := 18) (nx := s20_X5) (decH s20_P6 160 [0x395904904a390130,0x7985865751304969,0xb9168a9799657589,0x904b95a1d9a9c969,0xc96a03010109e900,0xa119079197a00919,0xa1f999e9599a298,0x354312121ba29aa1,0x418941213ca32131,0x1012121464eada1,0x101010210100a29,0x4040fa21a2021a2,0x303ad92af903a02a,20058160]) s20_cfg s20_I5 s20_N5 rfl (by decide +kernel)
def s20_X6 := toC16 s20_D6
set_option maxHeartbeats 0 in
theorem s20_N6 : 11 = s20_D6.length := by decide +kernel
def s20_P7 : List (List Nat) := [[9,10,0,30,31,24,27,25,33,28,34,29,26,32]]
def s20_D7 : List (List Nat) := decS s20_W 1 [3227685]
set_option maxHeartbeats 0 in
theorem s20_I7 : LevelN true s20_T 7 s20_D7 := levelStep_fast (nl := 11) (nx := s20_X6) (decH s20_P7 19 [0x9192090187650432,0x49101392]) s20_cfg s20_I6 s20_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_I7 (by decide +kernel)
def s21_T : Nat := 0x2e002e002e002e
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := []
theorem s21_Y : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Y (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32]
def s21_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s21_PM s21_QM (toC16 s21_t.cuts) (toC16 (s21_t.kws.map mkKwM)) := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s21_P3 : List (List Nat) := []
def s21_D3 : List (List Nat) := decS s21_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s21_I3 : LevelN true s21_T 3 s21_D3 := levelStep_fast (nl := 0) (nx := []) (decH s21_P3 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_I3 (by decide +kernel)
def s23_T : Nat := 0x8888bbfa8888bbfa
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,1,17)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xf000f000f000f000,3,[4,1,0],true),(0x555500005555,3,[2,3,1],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s23_y0 : SliceProp true s23_R s23_T (0xf000f000f000f000,3,[4,1,0],true) := mkSlice (w := 12) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y1 : SliceProp true s23_R s23_T (0x555500005555,3,[2,3,1],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y2 : SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y3 : SliceProp true s23_R s23_T (0xff00ff00ff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) s23_B s16_B s16_L (by decide +kernel)
theorem s23_Y : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨s23_y0,s23_y1,s23_y2,s23_y3,by simp⟩
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(2,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,6,7,8,9,11,12,13,15,19,23,27,31],[0,2,10,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Y (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,64,128,256,512,2048,4096,8192,32768,524288,8388608,0x8000000,0x80000000]
def s23_QM : List Nat := [1,4,1024,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,0x10000000,0x20000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s23_PM s23_QM (toC16 s23_t.cuts) (toC16 (s23_t.kws.map mkKwM)) := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0x4444444444444444,0xffffccccffffcccc,0xffaaffaaffaaffaa,0xf0f00000f0f0,0xfafafafafafafafa,0xffffff00ffffff00,0xfffff0f0fffff0f0,0xff000000ff00,0xcccc0000cccc,0xf000f000f000f0,0x5500550055005500],[0xeeeeeeeeeeeeeeee,0xfff0fff0fff0fff0,0x5050505050505050,0xffff00f0ffff00f0,0xfff00000fff0,0x5550555055505550,0xaafaaafaaafaaafa]]
def s23_P4 : List (List Nat) := [[0]]
def s23_D4 : List (List Nat) := decS s23_W 8 [0xb95a923015274055,0x1c9519640152301,0x5230905563018523,2297233]
set_option maxHeartbeats 0 in
theorem s23_I4 : LevelN true s23_T 4 s23_D4 := levelStep_fast (nl := 0) (nx := []) (decH s23_P4 1 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_X4 := toC16 s23_D4
set_option maxHeartbeats 0 in
theorem s23_N4 : 8 = s23_D4.length := by decide +kernel
def s23_P5 : List (List Nat) := [[0,1,2,4,10,9,7,11,5,8,6]]
def s23_D5 : List (List Nat) := decS s23_W 14 [0x3952923015274015,0x1595234014962401,0x4790162401695230,0x2893015234015623,0x152301856234016,0x199519240152309,35]
set_option maxHeartbeats 0 in
theorem s23_I5 : LevelN true s23_T 5 s23_D5 := levelStep_fast (nl := 8) (nx := s23_X4) (decH s23_P5 50 [0x2028071210101031,0x202090203412120,0x1061010451016519,4112]) s23_cfg s23_I4 s23_N4 rfl (by decide +kernel)
def s23_X5 := toC16 s23_D5
set_option maxHeartbeats 0 in
theorem s23_N5 : 14 = s23_D5.length := by decide +kernel
def s23_P6 : List (List Nat) := [[0,1,3,2,10,11,15,17,4,9,13,7,12,8,5,14],[16,6]]
def s23_D6 : List (List Nat) := decS s23_W 1 [2310165]
set_option maxHeartbeats 0 in
theorem s23_I6 : LevelN true s23_T 6 s23_D6 := levelStep_fast (nl := 14) (nx := s23_X5) (decH s23_P6 37 [0x210938017260541,0x149390291913032,0x8937901069259]) s23_cfg s23_I5 s23_N5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_I6 (by decide +kernel)
def s24_T : Nat := 0xaaaafffcaaaafffc
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0x3333333333333333,4,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s24_y0 : SliceProp true s24_R s24_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s24_B s19_B s19_L (by decide +kernel)
theorem s24_Y : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨s24_y0,by simp⟩
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,21,23,25,27,29,31],[0,1,16,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Y (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,33554432,0x8000000,0x20000000,0x80000000]
def s24_QM : List Nat := [1,2,65536,262144,1048576,4194304,16777216,67108864,0x10000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 1023 22 10 1024 0x40100401004010040100401004010040100401004010040100401 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff s24_PM s24_QM (toC16 s24_t.cuts) (toC16 (s24_t.kws.map mkKwM)) := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s24_P4 : List (List Nat) := [[0]]
def s24_D4 : List (List Nat) := decS s24_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s24_I4 : LevelN true s24_T 4 s24_D4 := levelStep_fast (nl := 0) (nx := []) (decH s24_P4 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_I4 (by decide +kernel)
def s25_T : Nat := 0xa8a8a8bca8a8a8bc
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0xffff0000ffff,5,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s25_y0 : SliceProp true s25_R s25_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s25_B s18_B s18_L (by decide +kernel)
theorem s25_Y : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨s25_y0,by simp⟩
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,4,5,7,11,13,15,19,21,23,27,29,31],[0,1,6,8,9,10,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Y (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,16,32,128,2048,8192,32768,524288,2097152,8388608,0x8000000,0x20000000,0x80000000]
def s25_QM : List Nat := [1,2,64,256,512,1024,4096,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,0x10000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s25_PM s25_QM (toC16 s25_t.cuts) (toC16 (s25_t.kws.map mkKwM)) := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s25_P5 : List (List Nat) := [[0]]
def s25_D5 : List (List Nat) := decS s25_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s25_I5 : LevelN true s25_T 5 s25_D5 := levelStep_fast (nl := 0) (nx := []) (decH s25_P5 1 [0]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_I5 (by decide +kernel)
def s26_T : Nat := 0xa8cc8800a8cc88
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,2,10),(4,5,21)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s26_y0 : SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s26_B s9_B s9_L (by decide +kernel)
theorem s26_Y : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨s26_y0,by simp⟩
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,7,10,11,14,15,19,21,23],[0,1,2,4,5,6,8,9,12,13,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Y (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,128,1024,2048,16384,32768,524288,2097152,8388608]
def s26_QM : List Nat := [1,2,4,16,32,64,256,512,4096,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff s26_PM s26_QM (toC16 s26_t.cuts) (toC16 (s26_t.kws.map mkKwM)) := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s26_P5 : List (List Nat) := [[0]]
def s26_D5 : List (List Nat) := decS s26_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s26_I5 : LevelN true s26_T 5 s26_D5 := levelStep_fast (nl := 0) (nx := []) (decH s26_P5 1 [0]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_I5 (by decide +kernel)
def s27_T : Nat := 0xaefeaefeaefeaefe
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := []
theorem s27_Y : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Y (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s27_QM : List Nat := [1,256,4096,16384]
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s27_PM s27_QM (toC16 s27_t.cuts) (toC16 (s27_t.kws.map mkKwM)) := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s27_P3 : List (List Nat) := []
def s27_D3 : List (List Nat) := decS s27_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s27_I3 : LevelN true s27_T 3 s27_D3 := levelStep_fast (nl := 0) (nx := []) (decH s27_P3 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_I3 (by decide +kernel)
def stop_T : Nat := 0xaac88801abcc8c
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,6,14),(4,0,16),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffffffff,9,[1,0,2,4,3],false),(0x5555555555555555,8,[3,1,2,5,4],false),(0xf0f0f0f0f0f0f0f,8,[1,0,5,4,3],false),(0xcccccccccccccccc,7,[4,3,5,2,0],true),(0xf0f0f0f,6,[1,0,4,3],false),(0xf000f000f000f00,6,[1,0,5,4],false),(0x5500550055005500,6,[1,2,5,4],false),(0x55555555,6,[3,1,2,4],false),(983055,4,[0,1,4],false),(0x55005500,4,[1,2,4],false),(0xf0f0f0f000000000,5,[0,1,3,4],false),(0xff00ff00,5,[1,0,2,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0x3333000033330000,4,[3,2,5,0],true),(0xffff0000ffff0000,5,[3,1,2,5,0],true),(0xff00ff00ff00ff,6,[0,1,4,2,5],false),(0xffffffff00000000,6,[1,0,2,4,3],false),(0xf000f00,4,[1,0,4],false),(0xc0c0c0c0c0c0c0c,4,[4,3,5,0],true),(5570645,4,[1,4,2],false),(0xa0a0a0a000000000,3,[1,4,3],false),(0x33330000,3,[3,2,0],true),(0x33333333,4,[4,0,2,3],false),(0xa0a0a0a,3,[1,4,3],false),(0xf0f0000,3,[3,1,0],true),(0xa0a0a0a00000000,3,[1,4,3],false),(0x500050005000500,4,[1,4,5],false),(0x303000003030000,3,[3,5,0],true),(0x444400004444,3,[5,2,3],true),(0x4444444444444444,4,[4,5,2,3],true),(0x303030303030303,4,[4,0,5,3],false),(0xc0c0c0c000000000,3,[0,3,4],false),(0xa0a0a0a0,3,[1,4,3],false),(0x5000500050005,4,[1,4,5],false),(0xcccc0000cccc,4,[5,2,3,0],true)]
set_option maxHeartbeats 0 in
theorem stop_y0 : SliceProp true stop_R stop_T (0xffffffff,9,[1,0,2,4,3],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y1 : SliceProp true stop_R stop_T (0x5555555555555555,8,[3,1,2,5,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y2 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,8,[1,0,5,4,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y3 : SliceProp true stop_R stop_T (0xcccccccccccccccc,7,[4,3,5,2,0],true) := mkSlice (w := 2) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y4 : SliceProp true stop_R stop_T (0xf0f0f0f,6,[1,0,4,3],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y5 : SliceProp true stop_R stop_T (0xf000f000f000f00,6,[1,0,5,4],false) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y6 : SliceProp true stop_R stop_T (0x5500550055005500,6,[1,2,5,4],false) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y7 : SliceProp true stop_R stop_T (0x55555555,6,[3,1,2,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y8 : SliceProp true stop_R stop_T (983055,4,[0,1,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y9 : SliceProp true stop_R stop_T (0x55005500,4,[1,2,4],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y10 : SliceProp true stop_R stop_T (0xf0f0f0f000000000,5,[0,1,3,4],false) := mkSlice (w := 36) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y11 : SliceProp true stop_R stop_T (0xff00ff00,5,[1,0,2,4],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y12 : SliceProp true stop_R stop_T (0xf0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y13 : SliceProp true stop_R stop_T (0x3333000033330000,4,[3,2,5,0],true) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y14 : SliceProp true stop_R stop_T (0xffff0000ffff0000,5,[3,1,2,5,0],true) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y15 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,6,[0,1,4,2,5],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y16 : SliceProp true stop_R stop_T (0xffffffff00000000,6,[1,0,2,4,3],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y17 : SliceProp true stop_R stop_T (0xf000f00,4,[1,0,4],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y18 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,4,[4,3,5,0],true) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y19 : SliceProp true stop_R stop_T (5570645,4,[1,4,2],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y20 : SliceProp true stop_R stop_T (0xa0a0a0a000000000,3,[1,4,3],false) := mkSlice (w := 37) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y21 : SliceProp true stop_R stop_T (0x33330000,3,[3,2,0],true) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y22 : SliceProp true stop_R stop_T (0x33333333,4,[4,0,2,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y23 : SliceProp true stop_R stop_T (0xa0a0a0a,3,[1,4,3],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y24 : SliceProp true stop_R stop_T (0xf0f0000,3,[3,1,0],true) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y25 : SliceProp true stop_R stop_T (0xa0a0a0a00000000,3,[1,4,3],false) := mkSlice (w := 33) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y26 : SliceProp true stop_R stop_T (0x500050005000500,4,[1,4,5],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y27 : SliceProp true stop_R stop_T (0x303000003030000,3,[3,5,0],true) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y28 : SliceProp true stop_R stop_T (0x444400004444,3,[5,2,3],true) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y29 : SliceProp true stop_R stop_T (0x4444444444444444,4,[4,5,2,3],true) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y30 : SliceProp true stop_R stop_T (0x303030303030303,4,[4,0,5,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y31 : SliceProp true stop_R stop_T (0xc0c0c0c000000000,3,[0,3,4],false) := mkSlice (w := 38) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y32 : SliceProp true stop_R stop_T (0xa0a0a0a0,3,[1,4,3],false) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y33 : SliceProp true stop_R stop_T (0x5000500050005,4,[1,4,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y34 : SliceProp true stop_R stop_T (0xcccc0000cccc,4,[5,2,3,0],true) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
theorem stop_Y : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_y0,stop_y1,stop_y2,stop_y3,stop_y4,stop_y5,stop_y6,stop_y7,stop_y8,stop_y9,stop_y10,stop_y11,stop_y12,stop_y13,stop_y14,stop_y15,stop_y16,stop_y17,stop_y18,stop_y19,stop_y20,stop_y21,stop_y22,stop_y23,stop_y24,stop_y25,stop_y26,stop_y27,stop_y28,stop_y29,stop_y30,stop_y31,stop_y32,stop_y33,stop_y34,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(31,[]),(28,[]),(32,[]),(8,[]),(12,[]),(24,[]),(13,[]),(26,[]),(33,[]),(27,[]),(30,[]),(34,[]),(5,[]),(23,[]),(10,[]),(6,[]),(3,[]),(15,[]),(22,[]),(25,[]),(14,[]),(19,[]),(12,[(2,1,3)]),(21,[]),(29,[]),(16,[]),(18,[]),(4,[]),(20,[]),(7,[]),(9,[]),(2,[]),(6,[(0,0,3)]),(1,[]),(6,[(2,0,3)]),(11,[]),(5,[(2,0,3)]),(1,[(2,1,4)]),(0,[]),(3,[(1,2,3)]),(6,[(1,0,3)]),(1,[(0,1,4)]),(5,[(0,0,3)]),(3,[(1,3,4)]),(10,[(2,1,3)]),(2,[(0,0,3)]),(6,[(0,0,3),(1,4,1)]),(2,[(2,0,3)]),(4,[(0,0,2)]),(17,[]),(5,[(1,0,3),(2,4,1)]),(5,[(1,0,3)]),(6,[(0,0,3),(1,4,2)]),(6,[(3,0,3)]),(3,[(1,0,3)]),(0,[(1,1,2),(0,4,5),(2,0,3)]),(2,[(0,0,3),(1,5,2)]),(1,[(0,1,4),(1,5,2)]),(6,[(1,0,3),(2,4,1)]),(3,[(1,2,4)]),(3,[(2,3,4)]),(2,[(1,0,3)]),(1,[(1,2,3),(0,1,4)]),(1,[(0,1,4),(1,2,3),(3,5,6)]),(1,[(2,1,4),(1,2,3)]),(1,[(0,1,4),(1,5,2),(1,3,6)]),(1,[(1,1,4)]),(2,[(3,0,3)]),(2,[(1,0,3),(2,5,1)]),(1,[(0,1,4),(1,5,3)]),(2,[(3,1,3)]),(5,[(3,0,3)]),(16,[(2,0,3)]),(5,[(0,0,3),(1,4,2)]),(2,[(1,1,2)]),(2,[(0,0,3),(1,1,2)]),(1,[(0,1,4),(0,0,2)]),(2,[(1,1,3)]),(1,[(3,1,4)]),(0,[(1,1,2),(0,0,3),(0,4,5)]),(1,[(1,2,3)]),(2,[(1,0,1),(2,0,3)]),(0,[(2,0,3),(0,0,3),(1,6,2)]),(7,[(0,1,3)]),(3,[(1,0,2)]),(0,[(1,1,2),(0,5,4)]),(0,[(1,1,2),(0,0,3),(2,5,6)]),(3,[(3,0,3)]),(0,[(0,0,3),(1,2,5)]),(1,[(2,1,4),(2,1,2)]),(3,[(1,0,1)]),(0,[(1,0,3),(2,5,1)]),(1,[(2,0,4)]),(1,[(1,1,4),(1,2,3)]),(6,[(1,0,3),(2,4,2)]),(2,[(2,0,1)]),(2,[(0,0,3),(1,1,2),(3,5,6)]),(3,[(3,0,1)]),(10,[(1,0,2)]),(0,[(1,1,2),(1,1,4),(0,0,3)]),(1,[(2,1,4),(3,1,4)]),(3,[(1,3,4),(1,1,4)]),(0,[(1,1,2),(0,0,3),(2,5,6),(0,4,5)]),(1,[(1,2,4),(1,2,3)]),(0,[(0,0,3),(1,5,1)]),(1,[(2,1,2)]),(1,[(3,2,4)]),(1,[(1,2,4)]),(2,[(2,0,3),(1,1,2)]),(1,[(1,1,4),(2,5,3)]),(1,[(2,1,4),(2,1,2),(1,2,3)]),(2,[(0,0,3),(0,1,4)]),(6,[(2,0,1),(1,1,2)]),(0,[(0,0,3),(2,4,5)]),(1,[(2,1,2),(1,1,4),(1,2,3)]),(1,[(0,0,2)]),(2,[(3,0,3),(1,1,2)]),(7,[(2,1,3)]),(2,[(1,0,1),(0,5,3)]),(1,[(1,1,4),(2,5,2)]),(0,[(0,0,3),(1,5,2),(2,4,5)]),(0,[(1,1,2),(1,1,4),(2,0,3)]),(1,[(1,2,3),(1,2,4),(3,6,1)]),(0,[(1,0,1),(2,0,3)]),(3,[(2,1,4)]),(1,[(1,2,4),(3,5,1)]),(1,[(1,2,4),(0,5,1),(1,2,3)]),(0,[(1,2,3),(0,5,4)]),(1,[(2,1,2),(1,2,3)]),(8,[(0,0,2)]),(0,[(0,3,4),(3,5,0)]),(2,[(0,1,4)]),(4,[(3,0,2)]),(4,[(3,1,2)]),(2,[(1,0,3),(2,5,2)]),(1,[(1,1,4),(2,1,2)]),(3,[(1,2,3),(2,5,4)]),(0,[(3,3,4),(3,5,0)]),(0,[(0,0,3),(1,1,2),(3,4,6)]),(0,[(0,0,4),(1,5,3)]),(0,[(0,0,4),(3,5,3)]),(1,[(2,1,2),(1,5,4)]),(1,[(3,1,4),(1,2,3)]),(14,[(1,2,3)]),(3,[(1,1,4)]),(2,[(1,1,2),(0,3,5),(2,0,6)]),(0,[(2,0,3),(1,1,2),(3,4,6)]),(1,[(2,1,4),(0,0,2),(1,2,3)]),(4,[(0,0,1)]),(7,[(1,1,3)]),(1,[(1,1,2)]),(0,[(1,1,2),(1,1,4),(0,0,3),(2,5,7)]),(5,[(1,0,3),(2,4,2)]),(1,[(1,2,3),(2,1,2),(1,6,4)]),(1,[(0,0,1),(1,5,4)]),(1,[(0,1,4),(0,0,2),(1,2,3)]),(0,[(2,0,3),(2,0,1)]),(3,[(1,2,3),(3,0,3)]),(3,[(2,3,4),(1,2,3)]),(4,[(0,1,2),(3,4,0)]),(0,[(1,1,2),(3,4,5)]),(0,[(1,1,2),(1,1,4)]),(8,[(0,0,2),(3,3,1)]),(0,[(1,1,2),(1,1,4),(3,0,3)]),(2,[(0,3,4)]),(2,[(1,0,1),(0,5,3),(1,2,6)]),(0,[(0,0,3)]),(0,[(1,1,2),(2,5,3)]),(1,[(1,2,4),(0,5,1)]),(1,[(0,0,2),(1,2,3)]),(0,[(1,1,2),(0,5,3),(1,0,6),(3,4,5)]),(7,[(0,1,3),(3,4,2)]),(0,[(0,0,3),(2,0,3)]),(0,[(0,0,3),(1,5,2),(3,1,6)]),(1,[(0,1,4),(0,0,2),(1,5,6),(1,2,3)]),(1,[(0,1,4),(0,0,2),(1,5,6)]),(1,[(1,1,4),(0,0,2),(2,5,6)]),(1,[(1,1,4),(0,0,2)]),(8,[(0,0,1)]),(1,[(1,1,4),(2,5,2),(3,3,6)]),(0,[(1,1,2),(1,0,3),(0,4,5),(2,6,7)]),(1,[(1,1,4),(0,0,2),(2,5,6),(1,2,3)]),(1,[(1,1,4),(0,0,2),(1,2,3)]),(2,[(1,0,1)]),(6,[(2,0,1)]),(1,[(2,1,4),(0,0,2)]),(2,[(2,0,3),(0,1,4)]),(1,[(0,1,4),(1,5,2),(0,0,6),(1,3,6)]),(1,[(3,1,4),(0,0,2)]),(1,[(3,1,4),(0,0,2),(1,2,3)]),(0,[(1,1,2),(3,0,3)]),(5,[(2,0,3),(3,0,3)]),(6,[(3,0,3),(2,0,3)]),(2,[(1,1,2),(0,3,5),(1,0,6)]),(2,[(1,0,3),(1,1,2)]),(0,[(1,1,2),(0,0,3),(1,5,6)]),(2,[(1,1,2),(0,0,5)]),(0,[(2,0,1),(3,5,3)]),(4,[(0,1,2)]),(0,[(1,1,2),(1,1,4),(1,0,3)]),(2,[(2,0,3),(2,1,4)]),(0,[(1,0,3),(2,5,1),(3,2,6)]),(3,[(1,0,2),(3,0,1)]),(5,[(1,0,1)]),(0,[(2,0,3),(1,1,5)]),(2,[(1,0,3),(2,1,4),(2,5,6)]),(0,[(1,0,3),(2,5,2),(1,1,6)]),(2,[(1,0,3),(1,1,2),(0,5,6)]),(5,[(2,0,1)]),(1,[(0,0,1)]),(1,[(2,0,4),(3,5,1)]),(0,[(3,1,3),(3,5,4)]),(2,[(1,1,2),(3,3,5)]),(1,[(0,1,4),(1,5,2),(1,2,3)]),(0,[(0,0,3),(1,5,2),(1,0,3)]),(0,[(3,3,4)]),(3,[(1,0,3),(3,0,1)]),(0,[(0,3,4)]),(0,[(2,0,3)]),(0,[(2,0,3),(1,0,1),(0,6,3)]),(0,[(1,0,1),(0,5,4)]),(2,[(1,1,2),(3,0,5)]),(0,[(0,0,4)]),(2,[(0,0,3),(2,1,4)]),(0,[(2,0,1),(1,5,3),(0,2,6)]),(1,[(1,2,3),(1,4,5)]),(2,[(1,1,2),(0,3,5)]),(2,[(1,0,3),(0,1,4),(2,5,6)]),(0,[(1,2,3)]),(1,[(0,1,4),(2,1,4)]),(2,[(1,0,3),(0,1,4)]),(2,[(0,1,4),(3,5,3)]),(2,[(2,0,3),(0,1,4),(1,5,6)]),(2,[(2,0,3),(0,1,4),(3,6,3)]),(1,[(0,1,4),(1,5,2),(0,0,6)]),(2,[(3,0,3),(0,1,4)]),(2,[(3,1,3),(1,5,0)]),(1,[(1,2,3),(2,1,5)]),(1,[(0,0,2),(1,2,3),(0,4,6)]),(1,[(0,0,2),(1,2,3),(0,4,6),(1,1,7)]),(1,[(0,0,2),(1,2,3),(0,4,6),(2,1,7)]),(0,[(1,1,2),(0,5,3),(3,4,5)]),(1,[(0,0,2),(1,2,3),(3,4,6)]),(9,[(0,1,2)]),(4,[(2,1,3)]),(0,[(1,0,1)]),(0,[(3,2,3)]),(0,[(1,0,1),(2,5,3)]),(2,[(1,0,1),(2,5,3)]),(4,[(3,0,1)]),(1,[(1,2,3),(0,4,5),(1,1,6)]),(0,[(1,0,1),(0,5,3),(1,2,6)]),(1,[(1,2,3),(1,1,5)]),(2,[(0,0,3),(0,1,4),(3,6,3)]),(0,[(2,0,2)]),(0,[(1,0,2)]),(0,[(1,0,3),(2,5,1),(0,2,6)]),(0,[(3,1,2),(0,0,3),(1,5,6)]),(1,[(2,1,2),(3,5,4)]),(0,[(1,0,2),(2,0,3)]),(1,[(2,1,4),(0,1,4),(1,6,2)]),(5,[(0,0,3),(3,4,2)]),(1,[(2,1,2),(1,5,4),(3,3,6)]),(0,[(0,0,3),(1,2,4)]),(0,[(1,0,3)]),(0,[(2,0,3),(2,0,2)]),(0,[(0,0,3),(1,0,3),(3,5,6)]),(1,[(0,1,4),(1,5,3),(3,2,6)]),(1,[(2,1,4),(0,1,4),(1,6,3)]),(0,[(0,0,3),(1,5,4)]),(0,[(1,0,1),(2,0,3),(2,5,6)]),(0,[(0,0,3),(1,5,2),(1,4,5)]),(0,[(0,0,3),(1,5,2),(1,0,3),(0,3,4)]),(0,[(0,0,3),(1,5,2),(0,3,4)]),(0,[(1,2,4)]),(3,[(1,2,3),(1,0,3)]),(1,[(3,1,4),(1,5,2),(1,2,3)]),(0,[(1,1,4),(0,0,3)]),(0,[(2,0,3),(1,2,4)]),(0,[(1,1,4),(2,0,3)]),(0,[(1,1,4)]),(0,[(1,1,3)]),(4,[(0,1,2),(1,0,4)]),(0,[(3,1,3),(3,5,0)]),(0,[(3,1,3),(1,5,4)]),(0,[(3,1,3)]),(0,[(0,0,3),(3,1,3)]),(0,[(2,0,3),(3,1,3)]),(0,[(1,0,3),(2,5,2),(0,3,4)]),(0,[(1,0,3),(2,5,2)]),(7,[(3,1,3)]),(1,[(1,1,4),(0,0,2),(3,6,1),(1,2,3),(0,5,8)]),(4,[(0,1,3),(3,4,2),(0,1,2),(3,6,0)]),(1,[(1,1,4),(0,0,2),(1,2,3),(0,5,7)]),(4,[(0,1,3),(3,4,2),(0,1,2)]),(0,[(1,1,2),(0,0,3),(2,5,6),(3,4,5)]),(4,[(0,1,3),(0,0,1)]),(4,[(0,1,3),(0,1,2),(3,5,0)]),(4,[(0,1,3),(0,1,2)]),(0,[(1,1,2),(1,0,3),(0,4,5)]),(1,[(3,1,4),(2,1,4),(1,2,3)]),(0,[(1,1,2),(1,0,3),(3,4,5),(2,6,7)]),(1,[(0,0,2),(3,5,1),(1,4,6)]),(1,[(0,0,2),(3,5,1),(1,4,6),(1,2,3)]),(1,[(1,1,4),(0,0,2),(3,6,1),(1,2,3)]),(1,[(0,0,2),(3,5,1)]),(1,[(0,0,2),(3,5,1),(1,2,3)]),(1,[(0,0,2),(3,5,1),(1,2,3),(0,1,7)]),(1,[(0,0,2),(3,5,1),(1,2,3),(3,1,7)]),(0,[(1,1,2),(0,0,3)]),(1,[(2,1,4),(0,0,2),(2,5,6)]),(1,[(2,1,4),(0,0,2),(1,6,4),(1,2,3)]),(0,[(1,1,2),(0,5,0)]),(1,[(3,1,4),(0,0,2),(1,5,6)]),(0,[(2,0,1),(1,5,3)]),(1,[(2,1,4),(0,0,2),(1,6,4)]),(1,[(2,1,4),(0,0,2),(3,6,1),(1,2,3)]),(1,[(2,1,4),(0,0,2),(3,6,1)]),(1,[(2,1,4),(0,0,2),(2,5,6),(1,2,3)]),(1,[(1,1,4),(1,2,3),(0,5,6),(2,1,2)]),(8,[(3,0,2)]),(0,[(1,1,2),(2,0,3),(3,0,3)]),(1,[(3,1,4),(0,0,2),(1,5,6),(1,2,3)]),(0,[(1,1,2),(3,0,3),(0,4,5)]),(0,[(1,1,2)]),(0,[(1,1,2),(2,0,3)]),(1,[(1,1,4),(1,2,3),(0,5,6)]),(0,[(2,0,1),(0,5,3)]),(0,[(1,1,2),(0,0,3),(2,0,3)]),(0,[(1,1,2),(0,0,3),(1,0,3),(3,6,7)]),(0,[(1,1,2),(2,5,0),(3,4,5)]),(1,[(0,0,2),(1,2,3),(3,1,6)]),(1,[(0,1,4),(0,0,2),(1,6,4),(1,2,3)]),(1,[(0,1,4),(0,0,2),(1,6,4),(1,2,3),(3,5,8)]),(1,[(0,0,2),(1,2,3),(0,1,6)]),(1,[(0,1,4),(0,0,2),(1,2,3),(3,5,7)]),(0,[(1,1,2),(0,5,4),(1,3,6)]),(1,[(0,0,2),(1,5,4),(1,2,3),(3,4,7)]),(1,[(0,0,2),(1,5,4),(1,2,3),(0,4,7),(2,1,8)]),(0,[(2,0,1)]),(1,[(0,1,4),(0,0,2),(1,6,4)]),(2,[(2,0,1),(1,0,3)]),(1,[(0,0,2),(1,5,4),(1,2,3),(0,4,7)]),(0,[(1,0,3),(2,0,2),(1,6,1)]),(0,[(1,1,2),(1,0,3)]),(1,[(0,0,2),(1,5,4)]),(0,[(1,1,2),(0,0,3),(1,0,3)]),(0,[(1,1,2),(0,5,4),(2,0,6)]),(13,[(1,1,2)]),(1,[(1,1,4),(0,0,2),(3,6,1)]),(0,[(2,0,1),(3,5,3),(2,0,3)]),(1,[(0,0,2),(1,5,4),(0,1,6)]),(0,[(1,1,2),(1,0,3),(2,6,1)]),(0,[(2,0,1),(2,5,2),(1,0,3)]),(1,[(0,0,2),(1,5,4),(0,1,6),(1,2,3)]),(1,[(0,0,2),(1,5,4),(1,2,3)]),(0,[(2,3,4)]),(0,[(0,0,3),(2,3,4)]),(0,[(3,0,4),(1,5,3)]),(0,[(1,0,3),(2,5,1),(0,3,4)]),(0,[(0,3,4),(0,0,3)]),(0,[(2,0,4)]),(0,[(1,1,2),(2,5,3),(3,0,5)]),(0,[(3,0,4),(3,5,3)]),(0,[(1,0,3),(2,5,1),(3,2,6),(1,4,6)]),(0,[(1,0,3),(2,5,1),(2,4,6)]),(1,[(0,1,4),(1,2,4),(1,2,3)]),(0,[(0,0,3),(1,5,2),(2,3,4)]),(1,[(0,1,4),(1,2,4)]),(0,[(0,0,3),(1,5,2),(3,3,4)]),(0,[(3,0,4)]),(0,[(0,0,3),(3,2,4)]),(0,[(0,0,3),(1,5,1),(1,0,3)]),(0,[(1,1,2),(3,0,5),(1,3,6)]),(0,[(1,0,3),(0,3,4),(0,0,3)]),(0,[(1,1,2),(0,0,4)]),(0,[(0,0,3),(1,0,3)]),(0,[(0,0,3),(1,5,1),(2,0,3)]),(0,[(2,0,1),(0,5,3),(1,4,6)]),(1,[(2,1,2),(3,5,4),(2,1,4)]),(0,[(2,0,1),(3,5,4)]),(0,[(0,0,3),(2,2,5)]),(0,[(0,0,3),(2,2,5),(1,1,6)]),(11,[(1,1,2)]),(0,[(2,0,1),(3,1,3)]),(0,[(0,3,4),(2,0,3)]),(0,[(2,3,4),(2,0,3)]),(0,[(3,0,3),(1,5,1)]),(1,[(3,1,4),(1,5,2)]),(0,[(3,0,3)]),(0,[(3,0,3),(3,2,4)]),(0,[(0,3,4),(3,0,3)]),(0,[(2,3,4),(3,0,3)]),(5,[(1,1,3)]),(5,[(1,1,3),(1,1,2)]),(0,[(3,2,4)]),(0,[(1,2,3),(2,5,1),(1,0,6)]),(0,[(1,2,3),(2,5,1)]),(0,[(1,2,3),(0,5,0)]),(1,[(1,2,4),(0,5,1),(1,3,6)]),(1,[(2,1,4),(1,2,4),(1,2,3)]),(0,[(3,2,3),(3,5,0)]),(0,[(0,0,4),(2,0,1)]),(0,[(2,0,1),(0,0,3)]),(0,[(1,0,3),(2,0,1)]),(4,[(2,0,1)]),(5,[(1,2,3),(2,4,1)]),(1,[(1,2,3),(2,4,5)]),(0,[(0,3,4),(2,0,1)]),(0,[(2,0,1),(3,3,4)]),(0,[(0,3,4),(1,3,4),(3,5,6)]),(0,[(1,3,4)]),(0,[(3,3,4),(1,5,1)]),(0,[(3,3,4),(1,5,2)]),(0,[(2,3,4),(3,5,0)]),(0,[(1,0,3),(0,5,4)]),(0,[(2,0,1),(1,5,3),(0,4,6)]),(0,[(1,0,3),(3,2,4)]),(0,[(1,1,2),(3,0,5)]),(1,[(1,1,4),(2,5,2),(2,0,6),(3,3,6)]),(1,[(1,1,4),(2,5,2),(2,0,6)]),(0,[(2,0,1),(1,5,3),(3,4,6)]),(0,[(2,0,1),(2,5,3)]),(0,[(1,0,3),(2,5,2),(2,3,4)]),(1,[(1,1,4),(2,5,2),(1,2,3)]),(0,[(1,0,3),(1,0,2)]),(0,[(1,0,3),(0,3,4)]),(0,[(1,0,3),(0,3,4),(2,5,6)]),(0,[(1,0,3),(2,3,4),(2,5,6)]),(0,[(1,0,3),(2,3,4)]),(3,[(2,2,4)]),(0,[(1,0,3),(2,5,4)]),(1,[(1,1,4),(2,5,3),(1,2,6)]),(0,[(2,0,3),(1,1,5),(0,4,6)]),(0,[(2,0,3),(1,1,5),(3,4,6)]),(0,[(2,0,3),(1,5,4)]),(0,[(2,0,3),(3,5,4)]),(1,[(2,1,4),(3,1,4),(1,6,2)]),(1,[(2,1,4),(3,1,4),(1,6,2),(1,2,3)]),(0,[(1,1,2),(1,1,4),(0,3,4)]),(0,[(2,0,3),(3,0,3)]),(0,[(2,0,3),(2,3,4),(3,0,3)]),(5,[(1,1,2)]),(0,[(2,0,3),(3,2,4)]),(1,[(2,1,4),(1,2,4)]),(0,[(3,1,2)]),(1,[(0,0,2),(3,5,1),(1,4,6),(1,2,3),(0,7,8)]),(9,[(1,0,1)]),(4,[(1,0,1)]),(0,[(1,1,2),(0,5,4),(1,1,6)]),(0,[(1,1,2),(0,5,4),(1,1,6),(2,3,6)]),(0,[(1,0,1),(2,5,4)]),(0,[(3,1,2),(0,0,3)]),(0,[(3,1,2),(1,0,3),(3,5,6)]),(0,[(3,1,2),(1,0,3),(2,6,1)]),(0,[(3,1,2),(1,0,3)]),(4,[(1,0,1),(0,4,3)]),(0,[(3,1,2),(2,0,3)]),(0,[(3,1,2),(3,0,3)]),(1,[(0,1,4),(2,2,5)]),(0,[(1,1,4),(0,5,0)]),(0,[(0,3,4),(3,5,0),(1,0,1)]),(0,[(1,1,4),(0,0,3),(2,5,6)]),(0,[(0,3,4),(1,0,1)]),(0,[(1,1,4),(1,0,3)]),(0,[(1,1,4),(0,3,4)]),(0,[(1,1,4),(0,5,3)]),(0,[(1,1,4),(2,5,3)]),(0,[(3,1,4)]),(0,[(1,0,1),(0,5,4),(2,3,6)]),(0,[(0,0,3),(3,1,4)]),(0,[(3,1,4),(1,0,3)]),(0,[(1,1,2),(0,5,0),(0,3,5)]),(0,[(1,1,2),(2,5,4),(0,3,5),(2,1,4)]),(0,[(1,1,2),(2,5,4),(0,3,5),(1,0,7),(2,1,4)]),(8,[(3,0,1)]),(0,[(1,1,2),(2,5,0),(3,4,5),(2,1,4)]),(0,[(1,1,2),(0,5,3),(2,0,6),(3,4,5)]),(0,[(1,1,2),(2,5,0),(2,3,6),(3,4,5)]),(0,[(1,1,2),(0,5,4),(2,3,6)]),(9,[(3,0,1)]),(9,[(3,1,2)]),(0,[(1,1,2),(2,5,3),(2,0,6)]),(0,[(1,1,2),(0,3,5)]),(0,[(3,1,2),(1,1,2),(0,6,3)]),(0,[(2,0,3),(3,1,4)]),(0,[(1,0,1),(0,5,3)]),(1,[(0,0,2),(1,5,4),(0,1,6),(1,2,3),(3,7,8)]),(1,[(1,2,3),(0,1,5)]),(1,[(1,2,3),(3,1,5)]),(1,[(1,2,3),(0,4,5)]),(1,[(1,2,3),(0,4,5),(2,1,6)]),(1,[(1,2,3),(3,4,5)]),(0,[(1,1,2),(0,3,4),(3,6,0)]),(0,[(1,1,2),(0,3,4)]),(0,[(1,1,2),(3,3,4)]),(0,[(1,0,1),(0,5,3),(2,2,6)]),(1,[(0,1,4),(1,5,3),(2,2,5)]),(15,[(1,3,4)]),(7,[(0,1,3),(1,4,2)]),(0,[(0,0,3),(1,0,1)]),(7,[(1,2,3)]),(0,[(1,1,2),(1,0,3),(0,5,6)]),(0,[(1,0,3),(1,0,1)]),(7,[(2,1,3),(3,1,3)]),(7,[(0,1,2)]),(7,[(2,2,3)]),(0,[(1,0,2),(0,5,3)]),(0,[(1,0,2),(2,5,3)]),(2,[(1,0,1),(1,0,3)]),(0,[(2,0,2),(1,5,1),(2,0,3)]),(7,[(2,1,2)]),(0,[(2,0,2),(1,5,3)]),(0,[(2,0,2),(3,5,3)]),(1,[(1,1,2),(1,1,4)]),(0,[(1,0,3),(2,0,2)]),(1,[(1,1,2),(2,1,4)]),(0,[(0,0,4),(1,5,1)]),(2,[(2,0,1),(1,5,3)]),(0,[(0,0,4),(1,5,2)]),(0,[(2,0,2),(1,5,1)]),(0,[(1,0,4),(0,5,3)]),(0,[(1,0,4)]),(0,[(2,0,4),(1,5,3)]),(0,[(3,1,3),(3,5,0),(2,4,5)]),(0,[(3,1,4),(3,0,3)]),(0,[(1,1,3),(3,1,3)]),(0,[(0,0,4),(1,1,3)]),(0,[(1,1,3),(0,5,0)]),(0,[(0,3,4),(1,1,3)]),(0,[(1,1,3),(0,5,4)]),(0,[(3,3,4),(1,0,1)]),(0,[(3,1,3),(1,5,0),(1,4,5)]),(0,[(3,1,3),(1,5,0),(2,4,5)]),(0,[(3,1,3),(1,0,5)]),(0,[(2,0,3),(1,1,2),(3,5,6),(3,4,6)]),(0,[(3,1,3),(3,5,0),(1,4,5)]),(0,[(2,0,4),(3,5,3)]),(0,[(3,1,3),(1,5,4),(1,0,3)]),(0,[(3,1,3),(1,5,4),(2,0,3)]),(0,[(3,1,3),(3,5,4),(0,0,3)]),(0,[(3,1,3),(3,5,4),(1,0,3)]),(0,[(3,1,3),(3,5,4),(2,0,3)]),(0,[(3,1,3),(3,5,4),(3,0,3)]),(0,[(1,0,1),(0,5,4),(1,3,6)]),(0,[(0,0,4),(3,1,3)]),(0,[(3,1,3),(1,0,3)]),(0,[(3,1,3),(3,0,3)]),(0,[(0,3,4),(3,1,3)]),(0,[(3,3,4),(3,1,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,7,10,11,14,15,16,17,19,21,23,24,35,39,43,46,47,49,51,53,55],[0,1,4,5,6,8,9,12,13,18,20,22,25,26,27,28,29,30,31,32,33,34,36,37,38,40,41,42,44,45,48,50,52,54,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Y (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,128,1024,2048,16384,32768,65536,131072,524288,2097152,8388608,16777216,0x800000000,0x8000000000,0x80000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x80000000000000]
def stop_QM : List Nat := [1,2,16,32,64,256,512,4096,8192,262144,1048576,4194304,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x100000000000,0x200000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 550 550 0x3ffffffffff 22 42 0x40000000000 0x40000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff stop_PM stop_QM (toC16 stop_t.cuts) (toC16 (stop_t.kws.map mkKwM)) := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffffffff00000000,0xcccc0000cccc,0xfffffffff0f0f0f0,0xfafafafafafafafa,0xcccc0000cccc0000,0xfffffffffafafafa,0xfa00fa00fa00fa00,0xffffccccffffcccc,0xfcfcf0f0fcfcf0f0,0xffffffffaaaaaaaa,0x5555555550505050],[0x5555444455554444,0x5555000055550000,0xc0c0c0c0c0c0c0c,0xffffffffcccc0000,0x3333000033330000,0xfffff0f0fffff0f0,0xffaaffaaffaaffaa,0xff000000ff000000,0xaa00ff00aa00ff00,0xff00f000ff00f000,0xf000f000f000f00,0xff000000ff00,0x4444444444444444,0xffffaaaaffffaaaa,0x5ff000005ff0000,0x5555505055555050],[0xfaaafaaafaaafaaa,0x5500550055005500,0xccccc0c0ccccc0c0,0xffff0c0cffff0c0c,0x3333ffff3232fafa,0x3300ff003300ff00,0xfa00fa00fa00fa,0x5ff05ff00fa00fa,0xf0f00000f0f0000,0xffff0000fafa0000,0x3333cccc3333cccc,0xeeee0000eeee0000,0x4cc04cc04cc04cc,0xfafa0000fafa,0xfffffa00fffffa00,0xcc00cc00cc00cc00],[0xff55ff00ff55ff00,0xfffffffffcfcf0f0,0xcccc0404cccc,0x5050505050505050,0xf0f0c0c0f0f0c0c,0xeeeeaaaaeeeeaaaa,0x404040404040404,0xeeeeeeeeeeeeeeee,0xaeaeaeaeaeaeaeae,0x8888cccc8888cccc,0xffff0000fafa,0xfefefafafefefafa,0x4444000044440000,0x505040405050404,0x3232fafa3232fafa,0x5ff04cc05ff04cc],[0xff000000ff0000,0xfcfcfcfcfcfcfcfc,0xffffcccc,0xffff4444ffff4444,0x3333333332323232,0xccccccccc8c8c8c8,0xffffccccfefecccc,0xbbbb0000bbbb0000,0x3030f0f03030f0f0,0xffffffff44440000,0x5555555554545050,0xfffffafafffffafa,0xffffcc00ffffcc00,0xc8c8c8c8c8c8c8c8,0xaaaaeeeeaaaaeeee,0xff00ff00fa00fa00],[0xffffff00ffffff00,0xff00f000ff00f0,0xcccc00cccccc00cc,0xf4f4f0f0f4f4f0f0,0xf5f5f0f0f5f5f0f0,0xcccccc00cccccc,0xffccff00ffccff00,0xc0c00000c0c,0xcccc8888cccc8888,0xddddccccddddcccc,0xbb00ff00bb00ff00,0xf3f30000f3f30000,0xccff0000ccff0000,0xff00cc00ff00cc00,0x55554444,0x500050005000500],[0xffffffffeeeeaaaa,0x5454505054545050,0xffff0404ffff0404,0xffffccccfafac8c8,0xfff0fff0fff0fff0,0x444400004444,0x3333303033333030,0xaaaaffaaaaaaffaa,0xfffffffffa00fa00,0xfefef0f0fefef0f0,0xcccc0404cccc0404,0xfa00fb00fa00fb00,0xf0f0f0f0a0a0a0a,0xf0f0c0c,0xfb00fb00fb00fb00,0xff00fa00ff00fa00],[0xff00ff00fa00fa,0xff00f300ff00f300,0x3300330033003300,0xffff3300ffff3300,0xf300f300f300f300,0xff003300ff003300,0xfeccfeccfeccfecc,0xff004400ff004400,0x5555555544440000,0x44cc00cc44cc00cc,0xaa00ee00aa00ee00,0xdddd5555dcdc5050,0xfe00fa00fe00fa00,0x5ff05ff00f000f0,0x505000005050000,0xfcfc0000fcfc0000],[0xc0c0ccccc0c0cccc,0xf0f0f0f0c0c0000,0xcccc0000cccc0404,0xfeccfa00feccfa00,0xcc00cc00cc00cc,0x33ff000033ff0000,0xcc000000cc00,0xee00ee00ee00ee00,0xafafaaaaafafaaaa,0x5454545454545454,0xeeaaeeaaeeaaeeaa,0xdcdc5050dcdc5050,0xccccc8c8ccccc8c8,0xffff4444,0xcccc0000cdcd0000,0xfa00feccfa00fecc],[0xeeee0000eeee,0xf3f3f0f0f3f3f0f0,0x3333ffff3030f0f0,0xbabafafababafafa,0xf0f04040f0f0404,0xafafaeaeafafaeae,0xffffffffcccc8888,0xff44ff00ff44ff00,84214788,0xfffffffffefefafa,0xfafa0000fafa0000,0xffff00ccffff00cc,0xfff0f0f0fff0f0f0,0xfbfb0000fbfb0000,0xaeae0000aeae0000,0xffffffffeeee0000],[0xffffffffccccc0c0,0xaaaaaeaeaaaaaeae,0xfcfcf8f8fcfcf8f8,0x88888c8c88888c8c,0xfb33fa00fb33fa00,0xffff04ccffff04cc,0x4cc000004cc,0xffff3333fafa3232,0xccccc800ccccc800,0x44444444,0xff330000ff330000,0xfefefefefefefefe,0xffaaaaaaffaaaaaa,0x1111000011110000,0xc0c00000c0c0000,0xcc000000cc000000],[0xcc00cccccc00cccc,0xaeae0000aeae,0x5050404050504040,0x5555040455550404,0xff000c00ff000c00,0xff55ff44ff55ff44,0xffffffff0c0c0000,0xafafafafaeaeaaaa,0xfe00f000fe00f000,0xcccc0000c8c80000,0xfecc0000fecc0000,0xcfcf0f0fcece0a0a,0x555044405550444,0xe0e0e0e0e0e0e0e,0xf4f4f4f4f4f4f4f4,0xfcfc0000fcfc],[0xcccccc00cccccc00,0xbbaabbaabbaabbaa,0xbbbbaaaabbbbaaaa,0xcc000000cc0000,0xffffffff0000fafa,0xddddcccc,0xfffffffffcfc0000,0x3333ffff2222aaaa,0xeeeee0e0eeeee0e0,0x404cccc0404cccc,0xd0d0c0c0d0d0c0c,0xffff0c0c,0xffffc8c8ffffc8c8,0xffffffffc8c8c8c8,0xeeaaaaaaeeaaaaaa,0xafaf8c8cafaf8c8c],[0x3000f0003000f00,0xeeeeeaeaeeeeeaea,0x5151505051515050,0xffff0000ffff4444,0xff004400ff0044,0xcc0ccc00cc0ccc,0xeeeeaaeeeeeeaaee,0xfb330000fb330000,0xaf00ae00af00ae00,0xffffffff3232fafa,0xcccc0000c8c8,0xab00af00ab00af00,0xff05ff04ff05ff04,0xffff3333ffff3232,0xc800ccccc800cccc,0xff05cc04ff05cc04],[0xff0ccc00ff0ccc,0x4cc000004cc0000,0xfecc0000fecc,0xff55fe44ff55fe44,0xc0c0c0c,0x55005500,0xf000f00,0xf0f0fcfcf0f0fcfc,0xffffffffffffaaaa,0x1100ff001100ff00,0xcff00000cff0000,0x300ff000300ff00,0xffff0000ffff00,0xaaaaaaaaaeaeaeae,0xc8c8ccccc8c8cccc,0xffffee00ffffee00],[0xfa00ff00fa00ff00,0xaaaaaaaaffffeeee,0x3330fff03330fff0,0xc8c80000c8c8,0x3300770033007700,0x3322ffaa3322ffaa,0xdddddcdcdddddcdc,0xfc00f000fc00f000,0xbbbbccccbbbbcccc,0xba00fa00ba00fa00,0x1111ffff1010f0f0,0xaaaa8888afaf8c8c,0xfffffffffefef0f0,0x888888888d8d8c8c,0x3232323232323232,0xfffffffffcfcfcfc],[0xf3f0f3f0f3f0f3f0,0xf0f0000,0xf0f0a0a0f0f0a0a,0xffffffffeeeeeeee,0x550000005500,0xff00aa00ff00aa00,0x3333222233332222,0xffffeeeeffffeeee,0x5500000055000000,0xff00ffccff00ffcc,0xcc000000cc,0xf000ff00f000ff00,0xbb00bb00bb00bb00,0x4400440044004400,0xc000c000c000c00,0xcc00ff00cc00ff00],[0xf0000000f00,0xf0f04040f0f04040,0x5555555555555050,0x5555440055554400,0xccffc0f0ccffc0f0,0xff00ff00cc000000,0x5555555554545454,0xabab0000abab0000,0xfffffffffafa0000,0x1010505010105050,0x40400000404,0xf000f300f000f300,0x11ff000011ff0000,0xfff0f3f0fff0f3f0,0xffff0c00ffff0c00,0xfffff300fffff300],[0xa0a0e0e0a0a0e0e,0xcccccccccccc8888,0x3737000037370000,0xffff0000bbbb0000,0xffccfcccffccfccc,0xffffffffcc000000,0xaa00ee00aa00ee,0xb0b0f0f0b0b0f0f0,0xbbaaffaabbaaffaa,0xf0f0f0f0fffffcfc,0xdd55cc00dd55cc00,0xfcfff0f0fcfff0f0,0xaaaaeeaaaaaaeeaa,0x3030707030307070,0x4444404044444040,0xfefe0000fefe0000],[0xc4c4c0c0c4c4c0c0,0xfcf0f0f0fcf0f0f0,0x5d5d0c0c5d5d0c0c,0xff0c0c0cff0c0c0c,0xffff0e0effff0e0e,0xaa00bb00aa00bb00,0x55004400550044,0xffffaeaeffffaeae,0x1010f0f01010f0f0,0xeeee00eeeeee00ee,0xccccc0ccccccc0cc,0xeeee2222eeee2222,0xfefeccccfefecccc,0xfefe0000fefe,0x5555444450504040,0xaaaaaaaaafafaeae],[0xaa00aa00ff00ee00,0xfe00fa00fe00fa,0xaa00aa00bb00ff00,0xfaaafbaafaaafbaa,0x3333cccc,0x3333fafa3333fafa,0x2300af002300af00,0xff00fb00ff00fb00,0xffffffffdcdc5050,0xaa00fb00aa00fb00,0xffffffff54545050,0xafafaeae,0x3030c0c03030c0c,0xbb11ff00bb11ff00,0xfeaafaaafeaafaaa,0xee0eee00ee0eee],[0x505050504040000,0xafaf8c8c,0xaaaa0000abab0000,0xaf008c00af008c00,0xffffffffbabafafa,0xee44ff00ee44ff00,0xff00fcccff00fccc,0x33ccff0033ccff00,0xeeeee2e2eeeee2e2,0xfa00fffffa00fafa,0xfa000000ff050000,0x5ff04cc00fa00c8,0xfa00c800ff05cc04,0xffccffccffccffcc,0xfffffffffffff0f0,0xfcf0fcf0fcf0fcf0],[0xf0f0fff0f0f0fff0,0x55550000,0xffaa0000ffaa0000,0xffaa0000ffaa,0xfff00000fff00000,0xff00cc00ff00cc,0xffcc0000ffcc,0xee00ee00ee00ee,0xfc00fc00fc00fc00,0xccc0ccc0ccc0ccc0,0xffcc0000ffcc0000,0xfff00000fff0,0xf0000000f000000,0xffccccccffcccccc,0xcc88cc88cc88cc88,0xccccffccccccffcc],[0xcfcfcccccfcfcccc,0xbbbbb0b0bbbbb0b0,0xfe00fe00fe00fe00,0xf1f10000f1f10000,0xfffcfff0fffcfff0,0x44ff000044ff0000,0xf3ff0000f3ff0000,0x33ff30f033ff30f0,0xffff5454ffff5454,0x3ff000003ff0000,0xfc00f000fc00f0,0xccccccccccccc0c0,0xf4f40000f4f40000,0xff00ff00ff00f000,0xaaaaaaaaafafaaaa,0xccccccccc0c0cccc],[0xfcfca8a8fcfca8a8,0xff00ff00aa00ff00,0x3300ff00,0xcccccccc8888cccc,0xffff3232ffff3232,0x3377000033770000,0xa8a8fcfca8a8fcfc,17476,0xccffcc00ccffcc00,0xbbff0000bbff0000,0xffffccc0ffffccc0,0xffff4400ffff4400,0xffffbb00ffffbb00,0xfffffc00fffffc00,0xf5f5f4f4f5f5f4f4,0xff0fff0cff0fff0c],[0xcdcd0000cdcd0000,0xff00ff00ee00ee00,0xff00ff0000003300,0xfcfc3030fcfc3030,0xffcccc00ffcccc,0xfcfc00fcfcfc00fc,0xf3f0fff0f3f0fff0,0x3333ff003333ff00,0x333f0000333f0000,0xfcfcfc00fcfcfc,0xffffcc88ffffcc88,0xff444444ff444444,0xffffeeaaffffeeaa,0xffffbbaaffffbbaa,0xff00ee00ff00ee00,0xbbffaaaabbffaaaa],[0xffcc00ccffcc00cc,0xaaaafefeaaaafefe,0xf0f0e0e0f0f0e0e,0xc0cff0c0c0cff0c,0xccccc000ccccc,0xffffffff32323232,0xff00ff00cc0000,0xffffffffffccff00,0xeeccffcceeccffcc,0xccccff00ccccff00,0xff00ff00ffffffcc,0x33ff22aa33ff22aa,0x5151000051510000,0x1155000011550000,0x545400005454,0x5555110055551100],[0xffff0000ffff0c0c,0xf4f40000f4f4,0x1100550011005500,0xffffeeee,0x7755330077553300,0xffff0000eeee,0xffff0000fcfc0000,0xffff0000f3f30000,0xeeffaaaaeeffaaaa,0xccff88aaccff88aa,0x5454000054540000,0x4455000044550000,0xf0fcf0f0f0fcf0f0,0xffffffff00cc0000,0xc0c0c4c4c0c0c4c4,0xff00ff0cff00ff0c],[0xcccc0044cccc0044,0xfafac8c8fafac8c8,0x44cccc0044cccc,0xf3f3a2a2f3f3a2a2,0xf300ff00f300ff00,0xff00ccccff00cccc,0x4f4f44444f4f4444,0xfbfbaaaafbfbaaaa,0xffff0000eeee0000,0xcf0fcc00cf0fcc00,0x3f0f33003f0f3300,0x5050545450505454,0xffff0000fcfc,0x4040444440404444,0x44444400444444,0x88cccccc88cccccc],[0xcc44cc00cc44cc,0xee00ff00ee00ff00,0xfefeaaaafefeaaaa,0xaeaeaaaaaeaeaaaa,0xcccc000ccccc000c,0xc0ccccccc0cccccc,0x8c8c88888c8c8888,0xeaeaeeeeeaeaeeee,0xaaeeeeeeaaeeeeee,0x4444ff444444ff44,0x4444004444440044,0xcccc88cccccc88cc,0xccc00cc0ccc00cc,0xe0e0eeeee0e0eeee,0xeeeeee00eeeeee,0x5500440055004400],[0xbb33ff00bb33ff00,0xf050f040f050f04,0xcfcfc8c8cfcfc8c8,0xcdcdc8c8cdcdc8c8,0xffff0c0caaaa0808,0x5555555554540000,0xbbbbffffbabafafa,0x5555555544444040,0x11ff10f011ff10f0,0xff00ff00ff55ff44,0xffcc0000ffcc00,0xba00fa00ba00fa,0xf3f3fffff2f2fafa,0xffffffff0000c8c8,0xffffffffaa00bb00,0xaaaaaaaaffffaeae],[0xfefef2f2fefef2f2,0xffffffffeeee2222,0x3300cc003300cc00,0xfffffffffcfc3030,0x3030c0c03030c0c0,0xff00ff00aa00bb00,0xf3f3ccccf3f3cccc,0xf0f0f0f0e0e0000,0x5050505055555454,0xf5f5f5f5f4f4f0f0,0xfefe0404fefe0404,0xfcfc0404fcfc0404,0x3300cc003300cc,0x3333666633336666,0x9999cccc9999cccc,0xeeee22eeeeee22ee],[0x505fafa0505fafa,0x3030f0f02020a0a,0xf0f0f0f0e0e0a0a,0xaaaa0000aeae0000,0xf0f0c0c0f5f5c4c4,0xffff0c0cf0f00000,0xf5f5f4f4,0xff55ff44,0xff00cc0cff00cc0c,0xf0f0f0f0f5f5f4f4,0xff0033ccff0033cc,0xfe00f000fe00f0,0xeeccff00eeccff00,0xfaf0fbf0faf0fbf0,0x33333f3f30303030,0xbbbb4444bbbb4444],[0x3333ffff0000c8c8,0xffafeeaeffafeeae,0xaaaa0808afaf0c0c,0xfa00c800fa00c800,0xffffaeaefafaaaaa,0xfa50fb40fa50fb40,0xfffffa00fafafa00,0xcccc0404c8c80000,0xc800c800cc04cc04,0xffff0404fafa0000,0xfb33fb33fa32fa32,0xffff0c0cfafa0808,0xd0d05050c0c0000,0xffff05ffffff00fa,0xbbbbbfbfbabababa,0xffff04ccfafa00c8],[0x333337ff323232fa,0x133ffff0032fafa,0x5ff04cc00f000c0,0xff55ff44fa50fb40,0xcdff05ffccfc00f0,0xcdff05ffccfe00fa,0xfa00fb00ff05ff04,0xfa00c800ff0fcc0c]]
def stop_P3 : List (List Nat) := [[292]]
def stop_D3 : List (List Nat) := decS stop_W 7 [0xc07aea40221e37d4,0x7a31e241ea5a9b4d,0x7aea9b47a2ba5a40,0x197a5a9b40]
set_option maxHeartbeats 0 in
theorem stop_I3 : LevelN true stop_T 3 stop_D3 := levelStep_fast (nl := 0) (nx := []) (decH stop_P3 1 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_X3 := toC16 stop_D3
set_option maxHeartbeats 0 in
theorem stop_N3 : 7 = stop_D3.length := by decide +kernel
def stop_P4 : List (List Nat) := [[22,552,30,551,2,556,555,162,7,294,291,553,550,333,554,297],[0,13,338,187,474,446,487,3]]
def stop_D4x0 : List (List Nat) := decS stop_W 32 [0x29699b507a2ea1c5,0x5a51907a01e2500b,0xa1d0312d150b21ea,0x1b4b50f6d2b210d5,0xea51907a26c51931,0xa1d02913b5dc0291,0xc07a29507a2b9ea5,0x2ea56de02921519d,0x5a1d07a29253907a,0xd0d93db5a1d0313b,0x37d5197a25a1c5a1,0xc507b424bd57026c,0x19026c37d5021ea6,0x2911b502143d6c5,0x7a25a51902911b57,0xba500b7a2ea5190b,0xa55b2921ba502921,0x29217de52921ba5,0x209143d5a5]
set_option maxHeartbeats 0 in
theorem stop_I4x0 : LevelN true stop_T 4 stop_D4x0 := levelStep_fast (nl := 7) (nx := stop_X3) (decH stop_P4 26 [0xc9319b9320a91098,0x6309539419248292,14244169]) stop_cfg stop_I3 stop_N3 rfl (by decide +kernel)
def stop_D4x1 : List (List Nat) := decS stop_W 32 [0xa2095a5033d21ba5,0xea6507a292ba5197,0x529254d11c50d2d1,0x20bd1ba50291ea9b,0x2699b5029218de50,0x5a502993d1bc5029,0xa507a2ea652091ea,0x1915a3b65052d21b,0x62d21ba55b321ba5,0xa21ba50216c21e50,0xa3b650216c9de500,0x10d50323d26a5715,0x7a209ea5033d209,0xd2143d50ade324c5,0xea502920910d5064,0x29207d6950a3d21,0x7a11e25064d21ea5,0x99b4017d21ea5190,662]
set_option maxHeartbeats 0 in
theorem stop_I4x1 : LevelN true stop_T 4 stop_D4x1 := levelStep_fast (nl := 7) (nx := stop_X3) (decH stop_P4 11 [0x9e90394979166959,119]) stop_cfg stop_I3 stop_N3 rfl (by decide +kernel)
def stop_D4x2 : List (List Nat) := decS stop_W 26 [0x323d2150324bd6a5,0xd292570a9d2925aa,0xc500a23d215190a9,0x907a64d2503210d5,0xde215e5d02926951,0x9b5029cde215029b,0xde22d2795192915a,0xa5a65197a25a650d,0x969507a2ccea521e,0x6d22d2f4d5dc00b2,0xd5a65195b319b50c,0xa51907a299b52143,0x29279ea507a2bce,0x31e215195b2919b5,0xe215dc02911c5029,10733]
set_option maxHeartbeats 0 in
theorem stop_I4x2 : LevelN true stop_T 4 stop_D4x2 := levelStep_fast (nl := 7) (nx := stop_X3) (decH stop_P4 15 [0x4696599089175890,169881]) stop_cfg stop_I3 stop_N3 rfl (by decide +kernel)
def stop_D4 : List (List Nat) := (stop_D4x0 ++ (stop_D4x1 ++ stop_D4x2))
theorem stop_I4 : LevelN true stop_T 4 stop_D4 := (LevelN_append stop_I4x0 (LevelN_append stop_I4x1 stop_I4x2))
def stop_X4 := toC16 stop_D4
set_option maxHeartbeats 0 in
theorem stop_N4 : 90 = stop_D4.length := by decide +kernel
def stop_P5 : List (List Nat) := [[0,2,3,22,30,7,13,5,102,181,50,8,609,626,1,129],[630,638,556,9,573,574,601,583,595,619,178,174,551,552,567,550],[553,592,627,575,581,632,557,563,239,170,591,586,566,319,560,629],[590,613,576,620,335,621,628,604,593,585,634,607,603,582,337,617],[481,205,554,624,568,555,187,322,564,293,559,304,303,561,558,571],[207,565,572,193,599,635,570,569,298,587,342,631,602,618,636,633],[584,578,579,588,597,615,616,296,65,608,610,307,308,611,606,145],[96,596,162,318,316,311,240,594,612,332,354,577,477,19,562,598],[639,637,600,243,473,227,535,614,605,623,475,233,320,622,48,159],[253,295,447,625,480,383,589,580,478,476,4,232]]
def stop_D5x0 : List (List Nat) := decS stop_W 32 [0xb2919b6700a2b216,0x2d6038217ce61900,0xe03229d160421ba7,0x5c6032f8d120e610,0x9029215c6a90d932,0x2921c6587a25a66a,0x619021ea5a61907a,0x79f4d6032a0e180e,0x95b29211c691d032,0xd82926734190e661,0x6593934912a650a9,0x1ea5a51991d0d932,0x12a6195b3211c602,0x8ce69d826a93938,0x15a619390312d165,0x50411bda6190b292,0x43d5a550426c37d6,0x4c63903427d16021,0x6d2b21650c6d22d2,0x670f6d2b2163bd0f,0x7aa021f9]
set_option maxHeartbeats 0 in
theorem stop_I5x0 : LevelN true stop_T 5 stop_D5x0 := levelStep_fast (nl := 90) (nx := stop_X4) (decH stop_P5 47 [0x5a54a49033d3a020,0x7c296c5c7a2416a,0x9c8c595c9a8a7c2,0xaba252bc7aac69aa,0x212923dccc79c]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x1 : List (List Nat) := decS stop_W 32 [0x9ce9967aa02100e6,0x5039d22d27960321,0x2921600b3240d696,0x90e8d29216190b5d,0x2921673902913b61,0x600a2169b967c5d0,0x29215193907a292,0x16193902913b6a1d,0xdc0291519c5d0292,0x921670b5d2921619,0xfd0321dfd670e8d2,0x90216c5702179d5f,0x143d6a1d03292161,0x6dc03411c6390292,0x1b94b668b393e941,0xba619dc032916193,0x42f90c696c90321,0x3e94916034e6d166,0xd67393e949168b39,0x169d1d6029a16980,162]
set_option maxHeartbeats 0 in
theorem stop_I5x1 : LevelN true stop_T 5 stop_D5x1 := levelStep_fast (nl := 90) (nx := stop_X4) (decH stop_P5 68 [0xa5060652ec043d71,0x10d0fc00d0fc1ead,0x3d0130d10d220d04,0xb50d0fa0fa40d5,0x9063d60d0970589,0x6573d280d00d70d0,0xd0bfaa0d997090d2,11088304]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x2 : List (List Nat) := decS stop_W 32 [0xace2163902921ea6,0x386670216c55069d,0x519390313b6a90d9,0x9c5d0321603822bd,0xea1c6bceaa032161,0x573901f999602921,0x3f7d16602696a80d,0xcda65d9345d86670,0x6029421ba6a90215,0x703216c60421bada,0x15a1c6503cce24c6,0x602921bc1c619292,0x23d289634254d11c,0xcc161903216c6034,0xa1d0d9382600b292,0x1d26965029411b6,0x6603411b32d607b4,0x29216c60349110d,0xd1bc670291b96619,13459]
set_option maxHeartbeats 0 in
theorem stop_I5x2 : LevelN true stop_T 5 stop_D5x2 := levelStep_fast (nl := 90) (nx := stop_X4) (decH stop_P5 52 [0x8cd0d20c0dea83d4,0x220d009093dbc090,0xa2421a3d130d080d,0x912b1b85a1901906,0x1431e0db970d3b00,0xb9d0d09da14]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x3 : List (List Nat) := decS stop_W 32 [0x10d6671d393412a6,0xdb550d932c660341,0x1903b5d216a1d031,0x2179d6060d421ba6,0x9667c932b166700a,0x7a292b96190291b,0x21ea600b29269519,0xc6034921ba600b29,0x95b021ea67029216,0x29216195b0b32161,0x95dc03869519001e,0x70215a3b6a1d0319,0x96ab96c90323d216,0xa619dc0d93860326,0x930914b6587a2095,0xa3b61907a25a5193,0xb38699b6190215,0xd93db670311b1a6,0xea60321ba4b61939,2695609]
set_option maxHeartbeats 0 in
theorem stop_I5x3 : LevelN true stop_T 5 stop_D5x3 := levelStep_fast (nl := 90) (nx := stop_X4) (decH stop_P5 69 [0xbc90ec04b3b04b03,0xd08b3a7b6b39695,0xa4201d50db3d9b2f,0x141590d019c3d067,0xdd904b044a21d11d,0x45099e95a0d41d31,0xaf905aaa2549e94a,0x5b03b2933]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x4 : List (List Nat) := decS stop_W 32 [0x29091603215c83d6,0x6032696ad1d67390,0x314b9b65087a64d2,0xbd1a6703811b6190,0x1939029091603212,0xb2921619032794b6,0x19dce029216195b0,0x3811b653932c12a6,0x29265815a3b66190,0x921b943d61900b7a,0x1ba503424bd89602,0xb6190321cfd60292,0x34110d6193254d14,0x6b0e02090bd16390,0x21bada65390d932c,0x92160321ba61d608,0x5d038269619e5d02,0x99661949d029216e,0x670113d9966701f9,0x88d166390349110d,1795]
set_option maxHeartbeats 0 in
theorem stop_I5x4 : LevelN true stop_T 5 stop_D5x4 := levelStep_fast (nl := 90) (nx := stop_X4) (decH stop_P5 43 [0x6911d0c9b97ab0b9,0xf999c9759469451d,0xdf0d9baa4561d40d,0x91d81dbb71d4bbe0,0xb3d3d3cb859a1d60,12]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x5 : List (List Nat) := decS stop_W 32 [0x32166190340d19b6,0x660321ba1a61991d,0x8269da66190334d1,0x9161903212d6960,0x90312d1bc619aa32,0x2091605d03215c61,0x20d0321ba609d029,0xc12d1619032ece16,0x1949d3214b61903c,0x85d69538254d11c6,0x3d60323d21996032,0xd9381b6393e9418,0xb386965082911b65,0x1650a9d29426dc00,0xad2696a67393e99a,0x99668b03215c603d,0x820969da6321d169,0x91661907a292cc60,0x955415a3b6670290,0x32a4d1ba600a2698,0]
set_option maxHeartbeats 0 in
theorem stop_I5x5 : LevelN true stop_T 5 stop_D5x5 := levelStep_fast (nl := 90) (nx := stop_X4) (decH stop_P5 25 [0xc9c1d2b3b1d80a30,0xdb50ae3d6d1d306b,0xa1d1291d93e1d]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x6 : List (List Nat) := decS stop_W 32 [0x24cf4d60325fd4c5,0x60342b210d60c6d3,0x811b4b6190d93db6,0x27960292091ea653,0x602921ea66190329,0x2fce1619029cc13b,0x19dc00b291619029,0x215a6619031bc3b6,0xd68b03229d16729,0x29091660302d2b21,0x3216702160e5190,0x1929215a6691d0de,0x411b61902911e216,0x6029209143d61903,0x92143d6670329279,0x279570322d279602,0xd16703f0e166700a,0xd320916190393d40,0xa6038209e6d61991,0x19029279550811bd]
set_option maxHeartbeats 0 in
theorem stop_I5x6 : LevelN true stop_T 5 stop_D5x6 := levelStep_fast (nl := 90) (nx := stop_X4) (decH stop_P5 56 [0xb404d99f1d79f3d6,0xcfb12d518a202de,0x6b2014d411a22d9a,0xdcad924d32d8930b,0x42d49af9491cc3f1,0xa52d56ba44d2134d,0xc0d16c3119c]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x7 : List (List Nat) := decS stop_W 32 [0x1bc3b650826c37d6,0x61903cc13b619029,0x93e94160329a110d,0x69600a2696a575d3,0x90d9389b600a29a1,0x7a2ea5032921ba61,0xb61901de29216190,0x9aa3216619021ea3,0x4d5c6aa2de032161,0x9603427d16603219,0x30a279600a20916,0x211bd6703198d667,0xc932b211bd60302d,0x927951907a292bc6,0xe2519039a166702,0x323d213de68b035,0x15c70e67022d2795,0xba603820910d6032,0x38207d696082921,0x60d8209696]
set_option maxHeartbeats 0 in
theorem stop_I5x7 : LevelN true stop_T 5 stop_D5x7 := levelStep_fast (nl := 90) (nx := stop_X4) (decH stop_P5 47 [0xd029122d32d60d19,0x42d41582dbb72d62,0x1d54046a9b1c1db5,0x91a9606d1d1c0274,0x92c0a36061954d7a,3]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x8 : List (List Nat) := decS stop_W 32 [0x72d66190d2d29166,0x5038254d69608269,0x329a696a6038699b,0x910d650d9826c60,0x192920915a6032c2,0xa26c6082096972d6,0xd6038293d6965087,0x92189d6190319baa,0xb66702921d5d6702,0x675b292166702913,0x3d211a670292199d,0xba603209696a6032,0x90292119d60d9382,0xa1f9670d2d291661,0x9603240d1ba67029,0x92189d61907a2920,0x61902921d5d61902,0x2913b661907a2926,0x966195b292166190,0x90292199d6082926,1]
set_option maxHeartbeats 0 in
theorem stop_I5x8 : LevelN true stop_T 5 stop_D5x8 := levelStep_fast (nl := 90) (nx := stop_X4) (decH stop_P5 42 [0xa3038b92d364d0c,0x60da58a91de9053c,0x971d1072d731dd92,0x2dfb492aba2d4ebe,0x350c2d0f9b]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x9 : List (List Nat) := decS stop_W 32 [0x915a619029219b6,0x667082deb1667292,0x95b0215a6700aeb1,0x7d21619dc0314b61,0x639034e6d1603492,0x32919b61902921ba,0x9896703a3d216190,0xaa320916960329a6,0x926966190efd2166,0x66190321d5d61902,0x195b32166190313b,0x2d216619062d2166,0x5a61900a21661908,0x19052d216675b021,0x1ba9961903a3d216,0xba6a9390d9386032,0x9029209696032c21,0x91ba603269a6d51,0x95060d821ba60292,2698438]
set_option maxHeartbeats 0 in
theorem stop_I5x9 : LevelN true stop_T 5 stop_D5x9 := levelStep_fast (nl := 90) (nx := stop_X4) (decH stop_P5 35 [0x2d84d02ba74d027b,0xc1d22a21d92dd2d6,0x12ac2db2da2d3cb0,0x391a01a860394c59,416]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x10 : List (List Nat) := decS stop_W 32 [0x292160292cc1ea6,0x600b29211c6194de,0x3214b619052d2091,0xa4060d826966a1d0,0xb60d2d21ea507a2e,0x3893d1bc60382699,0xf4d5029209194d60,0x95b320916022d279,0xd16619062d209161,0x19032f5d16190312,0xa20916dc03811c6,0x91603afd242d5190,0x3d2091605d033d20,0xd16038269ba61903,0xd279f4d619029293,0x605d029209160322,0x920916190a3d2921,0x19029207d16195b2,0xd292160829209696,0x19017d2921619064,0x190292f5d16]
set_option maxHeartbeats 0 in
theorem stop_I5x10 : LevelN true stop_T 5 stop_D5x10 := levelStep_fast (nl := 90) (nx := stop_X4) (decH stop_P5 66 [0xce2d089214db0e1d,0x94d5bfbeaeb5439,0xd79a4d61b7bf2d0c,0x9b4d13db1d082d03,0x84c4c33ca91b0d08,0x2d2a23d32c7961b,0x23d33981d03dc4d1,0x13dd4df2d12dab05,58577]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x11 : List (List Nat) := decS stop_W 23 [0x54d1619029259d16,0x2921bcea6190292,0xd2142d61902919b5,0x603ead2110d603b6,0x5d696a670d0e0a21,0x6190d93234d6032a,0x3d209160821ba72d,0xd68b033d20916703,0xec11a66032f8d142,0x209160321badb673,0x670a3d292168b029,0x4d2921675b292091,0xd167017d29216706,0x29259d1670292f5,0x329a5de167]
set_option maxHeartbeats 0 in
theorem stop_I5x11 : LevelN true stop_T 5 stop_D5x11 := levelStep_fast (nl := 90) (nx := stop_X4) (decH stop_P5 36 [0x1d005d1c422bf4d8,0x101dac51d8b3d2d6,0x232ce2d233c608dc,0x606052d25d615d2a]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5 : List (List Nat) := (((stop_D5x0 ++ (stop_D5x1 ++ stop_D5x2)) ++ (stop_D5x3 ++ (stop_D5x4 ++ stop_D5x5))) ++ ((stop_D5x6 ++ (stop_D5x7 ++ stop_D5x8)) ++ (stop_D5x9 ++ (stop_D5x10 ++ stop_D5x11))))
theorem stop_I5 : LevelN true stop_T 5 stop_D5 := (LevelN_append (LevelN_append (LevelN_append stop_I5x0 (LevelN_append stop_I5x1 stop_I5x2)) (LevelN_append stop_I5x3 (LevelN_append stop_I5x4 stop_I5x5))) (LevelN_append (LevelN_append stop_I5x6 (LevelN_append stop_I5x7 stop_I5x8)) (LevelN_append stop_I5x9 (LevelN_append stop_I5x10 stop_I5x11))))
def stop_X5 := toC16 stop_D5
set_option maxHeartbeats 0 in
theorem stop_N5 : 375 = stop_D5.length := by decide +kernel
def stop_P6 : List (List Nat) := [[0,2,7,1,13,5,9,3,22,8,4,23,10,19,21,12],[30,63,27,11,26,44,65,48,36,14,55,50,114,110,6,98],[96,147,40,79,153,86,718,122,182,49,155,145,176,29,797,648],[786,189,757,158,58,738,112,762,887,126,143,872,653,157,859,151],[617,716,700,689,842,646,28,858,51,604,46,111,159,180,165,42],[734,179,348,711,884,605,81,683,906,24,826,804,129,818,584,915],[831,679,282,841,570,171,685,670,193,706,623,713,732,863,745,857],[894,853,611,175,250,654,644,728,18,72,674,566,675,819,832,897],[836,917,898,736,714,567,770,603,824,132,790,742,639,574,116,810],[680,779,624,780,612,625,748,17,608,771,609,578,242,633,585,656],[641,665,839,754,849,740,550,556,671,672,813,760,637,658,642,647],[850,796,588,791,626,690,773,591,593,707,640,618,767,669,696,739],[727,557,764,854,855,856,792,860,627,682,778,667,138,581,843,886],[590,910,558,691,655,896,806,613,882,828,793,610,146,873,919,821],[802,883,735,812,835,830,326,833,834,746,840,865,805,814,820,572],[807,844,729,772,686,864,789,875,869,827,331,178,709,133,852,249],[212,769,666,329,607,717,723,697,596,597,743,580,892,662,559,563],[632,622,730,663,878,673,809,816,577,914,794,923,576,721,722,881],[902,560,568,573,777,708,907,698,866,888,659,616,602,635,726,823],[643,600,614,592,678,553,582,668,781,226,194,636,601,589,893,652],[599,699,845,684,710,719,650,630,598,554,555,851,310,317,315,272],[99,801,861,551,628,579,606,595,268,879,724,651,693,634,676,645],[586,677,629,862,712,889,895,340,681,899,900,351,901,664,649,355],[885,661,569,275,890,301,564,638,619,227,238,847,241,922,62,660],[687,688,692,752,838,905,657,874,837,715,815,768,891,349,302,594],[822,766,313,587,909,912,798,913,562,758,244,207,825,75,108,916],[868,911,808,903,491,811,784,306,750,775,785,788,880,737,795,783],[876,334,870,620,921,561,497,867,877,221,753,330,148,725,733,829],[803,704,904,776,846,705,196,848,920,765,703,749,136,908,782,918],[763,695,701,702,720,747,755,800,31,73,362,759,631,364,276,198],[231,202,552,472,213,33,230,799,565,787,102,438,191,234,235,20],[694,571,615,575,300,350,295,32,34,484,583,205,253,450,817,15],[394,104,260,53,751,871,761,621,243,187,741,379,774,25,186,101],[232,52,261,419,498,924,744,731,216,756,233]]
def stop_D6x0 : List (List Nat) := decS stop_W 32 [0xd11c7190d93821c7,0x991d032161903240,0x211c71903214b671,0x75390395d1600b34,0x55d17d7d034212ad,0x32181dca77032fb,0x916978b03421ca75,0x342ced797c90320,0x697960342795fd67,0xc6503279b4d60342,0x5038411b750d9324,0xe1f9719c90320917,0x3b6d21bb7504279,0x1ca78b034921ca75,0x50327989e6703492,0x9a1697c9032696a6,0x16703f7d216c9032,0x38292797791d032,0xbc4b750382792a75,0x7190342796190321,0x50b5d29421]
set_option maxHeartbeats 0 in
theorem stop_I6x0 : LevelN true stop_T 6 stop_D6x0 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 130 [0x8bd0217bd09db109,0xdd3d19bac3d1919e,0xdb0d0229e1972a0,0x19d0d2636319e3dc,0x14d04df3d9bd1394,0xb4194141524d4141,0xdabde0d531414144,0xbbd054deb5344d34,0x4d121739139f0dfb,0x294d1284d10974d6,0x10b4da4d164d0c0,0x939ba1c009009c4d,0x9a4901d191c191c0,0xbdcbd2cad4d9a149,0xfbd414140ebdd]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x1 : List (List Nat) := decS stop_W 32 [0x6989750e8d294217,0x1d03421ca703420c,0x11b77032fb186d77,0x421f2dca750d0d34,0xd17a9034219ad703,0xc6d324c6034209e6,0xd165032794c2a750,0x384d2169603426f,0x10ad750f6d42b217,0xc932174d665d0342,0x211c65032c21ca77,0xc600b38269619029,0x3418a1b70382691,0x132d770421f90c75,0x35d3209173903409,0xfd75032f8d1bb770,0x2b211a703428ad17,0xfb677c932b216703,0x7591d38216750382,0x3409167503214c2a,0x7029215a6190]
set_option maxHeartbeats 0 in
theorem stop_I6x1 : LevelN true stop_T 6 stop_D6x1 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 142 [0x9409214f4d0cde4d,0xd2a41915d4b405da,0x432a31cd49e39e25,0x59e1419419541943,0x2cd10a0910975151,0x94cd23cd011d35d3,0x5d1935d5cd2c1927,0xd69e2c8cd7cd6cd4,0xcdacd9cd021d1955,0x965d31d19dcdccdb,0x9231d231d1951951,0x4195725195ecd051,0xd670775d0fcdf4d1,0xd04c3c010990690d,0x41d2831a0d30991d,0x85d279e2725c2dd0,0x3dd75ca5d95d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x2 : List (List Nat) := decS stop_W 32 [0x26989650321f9bb7,0x5930d3420917c903,0x209175900a420917,0x5903419b659060d4,0xd34917703bcd216,0x7034279f4d65390d,0x42b21765d034212a,0xc77ac03211a7500a,0x938209750d932095,0x9170d93829c6a90d,0x5038fb6648d03820,0x38285d67a9038166,0xc14b7503826a6750,0x5aa382091719032c,0x389a16750399e216,0x4cb75041b9da6750,0x42f9698965390d93,0x4209175903491660,0x9034293d1759a8d3,0xd1675022d2794c65,7353391]
set_option maxHeartbeats 0 in
theorem stop_I6x2 : LevelN true stop_T 6 stop_D6x2 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 99 [0x9c5d109b5d1091,0x90835940fb5902,0x89e404046009009,0x996909169d5d1069,0x6a7e5d6a7c6ce5d1,0x7cc9380899e00903,0x8c0a9e5dd4dd2c93,0x42439c44d5bc9302,0x44b4083414142f4d,0x84025d6dd51d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x3 : List (List Nat) := decS stop_W 32 [0xc11a750e2d21b4d6,0xa7503a9e2167032e,0x382096a75032c212,0xcc1719029215a650,0x342091ba700b382,0x3421707b421c7d6,0x71d03426b17aab9e,0xb2a4d67c9331d216,0x9603492110d6503c,0x34921f2d60349216,0x47d665032f3d6a60,0xb750d93809677031,0x32c26b175038209f,0xa7502c20918fd750,0x3215c6502c2091d,0x2a750321f918d7a9,0x3421c9e671d03421,0x2110d67032186d60,0x7034219fdf2d7034,0x21e9e6034209d9e1,52]
set_option maxHeartbeats 0 in
theorem stop_I6x3 : LevelN true stop_T 6 stop_D6x3 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 134 [0xac31061d0963636,0x792bc7dd071d2102,0x16d06d27f5d24cd0,0xcdadd9dd8ddbc26d,0x9497a46d36d01907,0x900900900aa949a,0xd91d911910134340,0xe14ddd56dcddbdd1,0x9e4a4c31751e91b9,0x28028318087c6bc,0xea34cc3e5dcada38,0x94d94194d94ea576,0x89419466dedd194d,0x2942941894]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x4 : List (List Nat) := decS stop_W 32 [0x3a0d1650421f9e6,0x5c748d0382167539,0x3903809175032c21,0x216960421f9c7d67,0x177aa03e9217aa03,0x1f2dfc67aa03b6d2,0x417503afd2bb6032,0xc903eb1677dc00b3,0xadec165034fad167,0x77390313a1a7534f,0xa5d6a7539380912a,0x6773902921650382,0x31ab6619042172d,0x98977042091f97a9,0x903421ba70342096,0x341650326a04d65,0x16a903411b6d6d39,0x3427951d703423d2,0x17739030a21700ae,0x45d8166539034d8d,83]
set_option maxHeartbeats 0 in
theorem stop_I6x4 : LevelN true stop_T 6 stop_D6x4 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 131 [0xda20939105a30309,0x19549581de0d056c,0xd5f95776dfdd515,0x91d50eddc5dc534f,0xc4d3c91d039091d0,0x9601d601d6363a1d,0xfad9efa0b1dac30,0x70781d96d0fa86d,0x190701a3ed2ed1ed,0x4ed4141353538020,0x9635353c1d7c1d51,0xde9ee955ede94edd,0x59f9a6d59149bd6e,0x83b6d83190bf929]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x5 : List (List Nat) := decS stop_W 32 [0x8216719390380917,0x619dc00b34175aa3,0xa4d12ae7504211ae,0x7a9032a4d1650209,0x292796591d382091,0x5a71939029216508,0x8209183d755b0821,0x671904209172d703,0xa03218a719c90321,0x8999770421f9677a,0xaa0321a6d7739031,0x980d650324cded67,0x77042113d6750427,0x5d32167704dd3216,0x8277030a21b97703,0x3834d1671900bd93,0xc709d0342091750,0x7b4269896707b421,0x9bb6539041f99970,0x7c9393e92175021f,0x321bb7c42d7]
set_option maxHeartbeats 0 in
theorem stop_I6x5 : LevelN true stop_T 6 stop_D6x5 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 131 [0x1d7b3e1dd1dc6d05,0x424759e3d80f1d09,0x9ed3d03493494492,0xe6dfa0d6d109a1f,0x202d1df6d0fad6d,0x9aed01a9ed8ed7ed,0x2bed804905dbc01,0xc02d171ec5b02ced,0x195dedfc454a12df,0x507d140505343145,0xfdfedeed29029029,0x222dc93db0910910,0xd412414217d14890,0x5195f932d2112]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x6 : List (List Nat) := decS stop_W 32 [0x32c267c93e921b97,0x750d93825ad750d9,0x9413b71939032921,0x77032921b9753902,0xd934175c5d029421,0x53903491ca7a9390,0x2794c703411bbfd6,0x773900a21650322d,0x8db67503e2d21b4d,0x582920915a750d93,0xa03216503821cfd7,0x8a7504215a3b719a,0xd34216753903491,0x67033ae420917593,0x490d16759082d421,0x675900a421675903,0x32142d659060d421,0x92177034cb167aa0,0xa4d0bd178b0d0d34,0x739034183d650209,0x21d1d7390321691a,459530]
set_option maxHeartbeats 0 in
theorem stop_I6x6 : LevelN true stop_T 6 stop_D6x6 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 126 [0xd4dfa1fd316b9c29,0xd193fd2072fd227d,0x44fd048b67206296,0xd362932935a342d0,0x59290425d495fd51,0x295037d291295929,0x7fd6fd295929590,0x52db6d0929190297,0xb8c5157d16d247d0,0x385d67d00ae19727,0x15195ec62d7a07a0,0x8fd242419398f0d6,0xd0b5977d509fd449,0x90290290b59159af,2]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x7 : List (List Nat) := decS stop_W 32 [0x91671900b3240d17,0x2920915c7508290,0x1b97a90829209175,0x3903292171903292,0xca750324d21dfd77,0x21f918d650324d21,0x167590348dd16750,0x342119d759a8d342,0x7503229d181d7590,0xb91a75032c4df8d1,0xd9326d867032169,0x926750d982920975,0x530d38216750d982,0xd821674ae0382167,0x67503823ed6750ef,0x3821d5d7503890d1,0x82167503813b6750,0x675062d8216755b3,0x2942091750382e1d,0x675082d82167f1d0,0x1d0321fc6500a821,7]
set_option maxHeartbeats 0 in
theorem stop_I6x7 : LevelN true stop_T 6 stop_D6x7 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 64 [0xd9bc919bfd02055d,0xd1987dc91ae87dcf,0xa58b54d7202dfd72,0xd197690efd7697df,0x6a70b10e00e031ff,0x40e382d30e120e31,0x703c7db7d50e0a7d,0x34ec62d1b70]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x8 : List (List Nat) := decS stop_W 32 [0x181d663903169996,0x165393e949417503,0x34911b6a9390349,0x3427960342e6d165,0x21770384d1665ae0,0x4279b8d67e5d034,0xd20975052d821675,0x503814d267503814,0x8215c7508091da67,0xb7503a3d8217a903,0x8d032161900b3819,0x216ffd0324d21673,0x4d3903416a90324d,0x7dfc6507b2118d6d,0xc703426ae160321e,0x9034165039d32794,0xd6703216ab9775d3,0x212a9c70421b8d44,0x917b7d0382167038,0x5d03421719029420,414]
set_option maxHeartbeats 0 in
theorem stop_I6x8 : LevelN true stop_T 6 stop_D6x8 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 117 [0xd63636353a504d3a,0x9463636300d60e92,0xaed7d80315d9fd41,0xe7d63685853ae582,0x87d70ec903149091,0xe10da2d80edaf7d,0x8d8a0eccd010a19,0xffd6d95676256262,0x437a1a91535363e9,0xd5290504942a51d5,0x20234936328d2918,0x998538db0e0]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x9 : List (List Nat) := decS stop_W 32 [0x210c71949d034217,0x3b0d20917703b0d,0xf97539041f903d77,0xaa03218975aa0421,0x51d7590342792a77,0xa042100e7034212a,0xe166503cb281d65a,0x2df6d2b2175037a,0x38161938d0321650,0xb650324d16619dc0,0x34921ca7507b21b,0x34166700a21b9659,0x967a90d938268ae0,0x3821bc1c7190381b,0x7d1705d034209170,0x60d4209171903420,0x4d17702921b96190,0x1903419b61903425,0x411b75390d934917,0xd671d03416650d93,55124372]
set_option maxHeartbeats 0 in
theorem stop_I6x9 : LevelN true stop_T 6 stop_D6x9 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 131 [0x448d3e4d40406998,0x1deddc5ea48dfcdc,0xc0e10a0984ae83dc,0xb2d0090090090090,0xeacd0b2d0b2deed0,0x3935368d58de0ed0,0x8d02902902902901,0x6a7c42d8f0ea9297,0x1e89c0dc2d58c6d3,0x928894845d11e190,0xd02fbd08b21e0208,0x231ed2d08b5ae020,0x82b30d2b82b41e89,0x36ae3e2d5a39c82b,0x76467618f2d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x10 : List (List Nat) := decS stop_W 32 [0x1bca7a9390341ca7,0x503411b9ae750341,0x16a70342792a51d7,0x90d9382b97739032,0x917190320914b71,0x34293d171903492,0x1703401d26989719,0x49a16705d0349209,0x1d60341f2d665903,0x3411b1a710e03218,0x80d6034250d69650,0x765d0341667029a1,0x92091750d938234d,0x65829215a67502c2,0x34209171902921b9,0x619042091da7f1d0,0x70381b96703421ba,0x34166590349212a7,0xb16d7d034166aae0,0x3255d199773903f,0x8b0341667]
set_option maxHeartbeats 0 in
theorem stop_I6x10 : LevelN true stop_T 6 stop_D6x10 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 145 [0x420954229ea22936,0x1d51e19054d09119,0x7d61e89246d0998e,0x3d346d48147ae11,0xe643f2d83f2d35b,0x90414144b413d640,0xb029b4d02902902,0x88d16a18f0ea9290,0x26da8d98d72d8028,0xbb8d0aa0271e08b0,0x20aa70781ec2d08,0x1e7a89c1d7a8991e,0xdd2d56e0dbbdb1ea,0xdab3aab03a535323,0x8585716b96b9abd0,0x858566d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x11 : List (List Nat) := decS stop_W 32 [0x209177393e940917,0x17703419b67060d4,0x829217502c33d209,0x55b8292091750a3d,0x2916750864d29217,0x17d82921750d2d8,0x9d17508292f5d175,0x9390319965082925,0x1ba7539029409171,0xa93903418a703842,0x26b1759aa3420917,0x34921e7d6590349,0x3491668b0349166,0x42d7032c4d120e67,0x3216ad1d703e9421,0x1696700a21d1d670,0x1939031db6c900a2,0x941b967195b03216,0xf96703b0d2167502,0x7031b91a677c9021,0x7c90e3d216]
set_option maxHeartbeats 0 in
theorem stop_I6x11 : LevelN true stop_T 6 stop_D6x11 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 148 [0xd86864040500d92d,0xda2dc1e800986830,0x2e1e10ad1e10d110,0x2e20d8d02ef1ec8d,0x7dd32e102122e101,0x1d34d42e0803a03a,0x3038c0391eb0e7a8,0x83985868656d8686,0x9074d295110e6485,0x29e8d02902902902,0xe8da4d84d1091091,0xa03a33d03a009109,0xdf8d762e252e0803,0x920920982d72eb7,0x6d2d34d7992e82e2,0x9a2e1613d709d17,4241]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x12 : List (List Nat) := decS stop_W 32 [0x34160342b211bd7,0x5033d82091700d39,0x4091da75069d8216,0x671903421ba75390,0x21abca7f1d029421,0xa770b0d21f96a903,0x932d675939340912,0xb03492194d70341b,0x951d750311bbae68,0xc903279603cae427,0x1dcd675042179d67,0x827739031db67034,0x3804d6619390d93,0x1ca75038209fdd75,0x7390382696a90382,0x5b0321650294216c,0x216770401d21f977,0x675dd0321659aa34,0x3dae41676dd0321,0x92178b03e9492175,7356052]
set_option maxHeartbeats 0 in
theorem stop_I6x12 : LevelN true stop_T 6 stop_D6x12 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 154 [0x5a3031dd9919d891,0x9a8ae09ab2e10090,0xc1d0744d0c2e9ae0,0x3d4140948aced21e,0x136369903975dcc2,0x7fd5050537da6d29,0x3d03903a03a0d2e8,0x2e109db091091fd3,0x575349149091838e,0x2575719052050f2e,0xe02a03e04042a525,0x762626240d01ed03,0x965967b314141456,0x353565965965955,0x66992d606029d6]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x13 : List (List Nat) := decS stop_W 32 [0x2179d7a939031fc6,0x67503130e66500a4,0x211a74d75c9342b1,0x671900b329217703,0x421da6719029421,0x16603421f9c7d719,0xb03e9421759add34,0x1ba750349219ad78,0xd6739039a1670342,0x932c209770216a80,0x665052d82091750d,0xf1d03421675032c1,0x401d21775b029216,0x7703211ad997707b,0x911a7034209110d,0x77060d4216773903,0x8209170342b21eae,0x755b3820917530d3,0x9e1d75062d82091,0x7503812d16750382,0x50382f5d1]
set_option maxHeartbeats 0 in
theorem stop_I6x13 : LevelN true stop_T 6 stop_D6x13 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 128 [0x3c36363636fd5353,0xd0e31d13e0fd6909,0x779733e82e77923e,0x9381a0239d820279,0x2906c0706000d60c,0x12121291232d2950,0x49d10216a096b94d,0x43e69d59d2836b83,0x1417d175c5c243d0,0x79dd94d96b96b914,0xd8050d84013d466d,0x9d1020f8d2e1e350,0xe10a122eb0d14928,114]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x14 : List (List Nat) := decS stop_W 32 [0x4216c6500a820917,0xd60321d216999750,0x32181d6034cb2f2,0x970349209110d7a9,0x311bfc6034920916,0x97a9390d0d341750,0x344ad167703e9427,0x826b17734ec16670,0x6a9082091da7a903,0x38269b96508279da,0x29216195b0292160,0x190329211c71900b,0x219b719060d42167,0x3b0d26989619034,0x2091773903e91997,0x703217dd6703423d,0x7d167703e984d217,0x5020915cda75034f,0x292097a9038212a7,0x508292189d75087a,0xb7d03820917]
set_option maxHeartbeats 0 in
theorem stop_I6x14 : LevelN true stop_T 6 stop_D6x14 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 159 [0xd0bbaae3bfb1020,0x93499d252ed03b04,0xd9456da9dd91d934,0x1d6bae6851635351,0xa119f7dc9349cae6,0x5053e072004d1019,0x32eb9dc8d762e20,0xcd73e63ebcbc253d,0xd1913e93e79083e6,0xeb3ee0ea3e063d65,0x7983e71936dc3ea0,0x1933e19d3eadd73e,0x35d7bd7277922c2c,0x142482b02b80292e,0x29b96e9d957f9414,0xf7d0c4d03da95969,0xae14921b1d349dae,0x71d10a691c9d47de,102432]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x15 : List (List Nat) := decS stop_W 32 [0x921d5d7a1d038216,0x675087a292675082,0xb82921675082913b,0x4b6508292199d755,0x5034216c71903269,0x8a997190342119d7,0x707bb0d216739031,0xd3216aa032169997,0x5039d2794c67c9a2,0x21fae67c9041d216,0xb750a0d211d16034,0x87a2927539380914,0xad75069d42165390,0x29a1897d4d03421b,0x11d16703fb166703,0x7390341f2d650492,0x16e0d7030be42091,0x50e4da0d216703eb,0x2fb86d75031be216,0x7190382096975038,0x539082913b]
set_option maxHeartbeats 0 in
theorem stop_I6x15 : LevelN true stop_T 6 stop_D6x15 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 137 [0xe0990d9de2e0d9d0,0x3d30ee3eaed3fd52,0xe7e9d98dfae7f1e5,0xeb9d50e0f9da8d40,0x2520be195204e5f3,0xfdbb2a0402a19519,0xe14241424278099e,0x42a51d40095121b,0x134194529092909,0xd12114e29ae1d0ad,0x60c2e02be9a049e6,0xa39abb5d09d60d60,0xad24e40482930134,0xd200920a321314c1,0xe4ad3ad2ad34e021,16175684]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x16 : List (List Nat) := decS stop_W 32 [0x189d75c5d0829217,0x5032942797502942,0x13b675029421d5d7,0x755b294216750294,0xd21ab7502942199d,0x5034918a67a903cc,0x240e16507ba0d216,0x916507b49216504,0x750e4d492167aa32,0x3411b7a9034921ca,0x50322d4279750b1d,0x8292170321691a67,0x50e8d82921750b5d,0x32199675032be216,0x91650d934cb67190,0x321bb2a75939034,0xa6750d0d34916759,0x3411b3be7503491c,0x12d175042f979650,0x903216e0d7539038,0x5031ab1b61]
set_option maxHeartbeats 0 in
theorem stop_I6x16 : LevelN true stop_T 6 stop_D6x16 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 77 [0xd40a4064e120154e,0x4d43d197d4916941,0xa9474e69d67d5ade,0xb93976d8c1a91434,0x184e4902a131b939,0x93a4e771e94e5915,0x23d3036b07b99033,0x357b62d5b6ad2135,13621]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x17 : List (List Nat) := decS stop_W 32 [0x3415be6503414be6,0x750401d1f903d750,0x490d17504240e1f9,0x9034211d17593903,0xb16770321a5d6a7a,0x346be1675082d4e,0x4eb16770342b1675,0xa650340fd167500a,0x82172d6750d9825,0x12d16503217be619,0x77032c2091719032,0x19be7034920918be,0x67032fb167034209,0x50e492653903181d,0x268b032c20917503,0x341c0d6a903458d,0x94c770320916a7a9,0x34d8d167591d0327,0x427975042160e650,0x17503811b6503e2d,0xf1d038209]
set_option maxHeartbeats 0 in
theorem stop_I6x17 : LevelN true stop_T 6 stop_D6x17 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 92 [0x1adb4e2945943434,0xa0093093a1d3c84c,0xa4dd1904e2387ad1,0x209cbd5ddb0d6adc,0x8047a88adc4e4028,0xd4e16163636ab394,0x3493e4e470d8a9d6,0x4e419f3d24294239,0xd9ad3e2d5305e10f,0x7020abdc6d0adaa]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x18 : List (List Nat) := decS stop_W 32 [0x29216750382794b7,0x9170826972d51908,0x9420915a78b03820,0xa9967a1d03421652,0x650a0d21f9670318,0x209132d7504921f9,0x977030911a670349,0x3285d1675030a427,0x44d770329a16a770,0x7b4279603e2d421,0x9171903240d1675,0x32c2091705d032c2,0xa3b75087a25a6190,0x9038293d17508215,0x95d166703212d161,0x9967534ecd166503,0xe942128d7703b2d1,0x1603b6d42128d703,0x39d427965034976d,0x217032c4d142d650,65605332]
set_option maxHeartbeats 0 in
theorem stop_I6x18 : LevelN true stop_T 6 stop_D6x18 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 96 [0x39d873d202bad149,0x79d27ad04ad215e2,0x95d3be083d9970d8,0x25e025e42e0d9d0,0x95a6d89988ad1343,0x941964d02903953,0x2c1ecadda8a9d080,0xbe98d47d2b2ecad0,0x92ecd06da8d0f5d4,0x6393523cd01e8bd8,0x404393f0db9601d,56673]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x19 : List (List Nat) := decS stop_W 32 [0x382097503a0d10c6,0x7190d938267190d9,0x82091719032091db,0x38209170e705d03,0x2091719038207d17,0x8209172d719060d8,0x1675381b94b67190,0x8292695f1d08292,0x819b619038254d17,0x9671903199661903,0x708292167190341b,0x4910c65390324d16,0xed6a903421f97503,0x3409132d67703219,0x9967703c2d199670,0x739034cb17703e91,0x183d7a9034219fd7,0x7c9032b21703e942,0x8292700d032edd16,0x7539032c165390d9,0x9d0320915c]
set_option maxHeartbeats 0 in
theorem stop_I6x19 : LevelN true stop_T 6 stop_D6x19 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 125 [0xdb10945e35e10913,0xd3d49d0255e52d09,0x5d72d89da79d65e8,0x3d89221d80e870e0,0x4adaa75e0203ad6,0x271ac0d30ad85e02,0x295e19273d093d19,0xe85be11eebda5e89,0x23edcd8b5efed8b5,0xeb84a84a8008dc3e,0x97163631a873d282,0x290290fc8dad1611,0x31d5d9914c3c077d,0x39c036a1091c5e09,0xcada0ac30]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x20 : List (List Nat) := decS stop_W 32 [0x9213b6f1d0382167,0x4d7060d826951902,0x2942091703820919,0x17502942f5d1755b,0x32794c650294259d,0x1ca770321a6d6590,0x3d492091700d0342,0xd6032794cf4d6503,0x3813b70e2d42144,0x175390382e1d7539,0x7a292553903890d,0x8217190292cc1619,0x33d4209175c5d03,0x180e670d2d292165,0x5034f0d79603268d,0x21cafc7034183d66,0x9bb6703411b6a903,0x34217fd9c703216,0x21abe770342190e7,0x765d0321fed67034,0x591d0d9382]
set_option maxHeartbeats 0 in
theorem stop_I6x20 : LevelN true stop_T 6 stop_D6x20 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 176 [0x79a4e53d64e71d02,0x9df6d207e5e2d5e0,0x9716e06d06ef5ef,0xe40097ead03ad719,0xd43e404059d36e26,0x4ba4ba4ba742432d,0x4d4e4e8078fdd4ba,0x341cdf4e6dd5fd02,0x109109727d244e36,0x6dc9d0934916be09,0xd256e146eb8de9de,0x5cd193e776e66ef5,0xd07902fad046e86e,0x4e36d96ef5e11d63,0x2c4e4040a12a6e15,0xd574e0b6e2020bd0,0x34c6e680d580d580,0x3d5ebe0d65815d54,0x2e4b14b515151911,0xa9d6e50dd6e4141d,0x6a16909c3d1]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x21 : List (List Nat) := decS stop_W 32 [0x821671920d0d9326,0x19038219b719060d,0x213b619390340917,0x7a903421cad77029,0x210dd67c90331d21,0xd03427951d771d03,0xd603e921bb42d7a8,0x34211d1703416bf,0x9d70382091ba700d,0xd2d2921619038211,0x9619032921bc7190,0x9034215c70382cc6,0x62d21674a00a216a,0x700d03401d1674a0,0x91691a77390421f9,0xd03427951d70320,0x2d16670bdd0a2167,0x6c719052d2155030,0x93903214b7503821,0x996719032161dd71,0x3269891a65041f9]
set_option maxHeartbeats 0 in
theorem stop_I6x21 : LevelN true stop_T 6 stop_D6x21 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 168 [0x10910917be09188d,0xbfdbcd021a8ead02,0xd4fd41d02eb0b3e8,0xd5ad96d20270cd43,0x5293293519534785,0x502e6ecacad03293,0xe0202d8d020211d8,0x7e720279f3e12ef6,0xbd037e27e17e1bd0,0xfad2bd0521d0202,0x96161bed70d8be03,0x12d1274340964610,0x90590596ed721717,0xd09190989be80506,0x101bb1909e7d049,0x1926ad2fdbb3bc5e,0x219e3e209e1dbad2,0x212102da0d20e22d,1]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x22 : List (List Nat) := decS stop_W 32 [0x932d6590327996d6,0x7032169e0d603427,0x3e9416504113d996,0x96a57039a166a939,0xb660329a16960326,0x7534ec11a677031d,0x91da7190320940d1,0x9082920917539080,0x26967508291b9671,0x5087a292b9719038,0x2921ea6190292695,0xd2151903213b6190,0x50492091da719062,0x68da0e171900a215,0x96a90d9341675032,0x427d2091770310c9,0x3216034bbe21603,0x4920918fd7aacbe,0x16a670326fd1bb65,0x7052d2157032]
set_option maxHeartbeats 0 in
theorem stop_I6x22 : LevelN true stop_T 6 stop_D6x22 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 197 [0xda9515171e947e14,0x5393577d00d35307,0x7e44bd3955b393bd,0x94bd094bd092b4e5,0x920928d5f3d0920,0x1b5d0c1e91010e92,0x9061d4a84a80857,0x7e020293daad67e0,0xd87e85c2d9ad38d7,0x97b8dabe7adead5b,0x9719fad5bd02ad71,0x79bbe079779265d1,0x27197966e2dbecbe,0x63e297e1996e16e0,0x6e0928cd19d3e8dd,0x7d0927e5e27982da,0x9209217ea7ea7d2,0x81909c7d089d0919,0x9ec0fb0919098069,0xaddad1617cc6e190,0x985fbe65645ebe48,0x9529515151191806,0x7090390390]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x23 : List (List Nat) := decS stop_W 32 [0x7944d67052d213a6,0x9750d938b9670342,0x321db6750d98292b,0x6c71903821ba7190,0x902921bc65082921,0x91997038269bc61,0x16d6d03416619032,0x934912a6525d3492,0x92178b03ead21653,0x4279dbe6a90d0d34,0x91a6034279ebe603,0xd650fbe421670327,0x321c8d6700a21c8,0xa0d166700aeb2167,0xa6038cd2144d6503,0x19031db66700a213,0xda67f1d082920917,0x382e1db975081b9,0x9171903292cc175,0x703213b6708292]
set_option maxHeartbeats 0 in
theorem stop_I6x23 : LevelN true stop_T 6 stop_D6x23 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 195 [0x90d190d0990d190d,0xe7d20e2d303090d1,0x5e6cb7e34e020a0d,0x4e040d06916985e7,0x1bd07ed40d0bb3b1,0xe1bda5ec7e02d5e0,0x45d027e97e06e056,0x95e507206bd06bd,0xd393a1e88c0206bd,0x3d63ac635a395a10,0xddd190ced4e61652,0x5015014946196196,0x2959729729592950,0x2959729592959297,0x9a1d00910912959,0x39311c1d5d05e091,0x861616109616363,0xaa702084a52d84a8,0x77922bd86ed7eaad,0xaa4020293da7e020,0x6262767262]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x24 : List (List Nat) := decS stop_W 32 [0x3421f977062d215,0x166703209fb1700d,0x2167082d2157aa32,0x3209a4d17516d349,0x17030ce42796b0e0,0x1ce42165393e949a,0x12ce770321fd1650,0x345d41665002d2b2,0xd82700d0e4d42165,0x320915c750d9345,0x2091703820969619,0x670821da67a90294,0xd07b421674a0326a,0x996504c0e21f9700,0x50429a1f977021f9,0x3491603209169997,0x177390349168b390,0x196d51d67030a209,0xd77390344ad17032,0x211d16c9032169d1,3332]
set_option maxHeartbeats 0 in
theorem stop_I6x24 : LevelN true stop_T 6 stop_D6x24 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 140 [0x9d0dea4190919609,0x95957b39b9539541,0x4e92439375903903,0x32d18da91ce48fd2,0xd290590290590393,0x182ce8a910a69810,0x5e9cada03b6d0913,0x9a3d93d050727202,0x8b3d1a0283d1949c,0x2d148d7171434646,0x76d59909d14902d1,0x606cdd0605995ed,0x760d92d65060629d,0x4de90460d719760d,1304791]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x25 : List (List Nat) := decS stop_W 32 [0x8216c6a93903816,0x4217190321b94b75,0xd670292166503a3d,0xf0d11a703279ab51,0x5041f90c03d77032,0x3416703b2d20917,0x7032794c51d68b39,0xa29a17703e929a1,0xd6190d9382bc7703,0x821da6703827951,0x21719e5d03821719,0x349215c71949d038,0x4ed670320915c750,0x41f903d67d4d0321,0x99677321d1996650,0x77032c4d16032169,0xd696504113d03d6,0x6190292166190324,0x9dc03416504279da,0xe2165034921cad71,328896]
set_option maxHeartbeats 0 in
theorem stop_I6x25 : LevelN true stop_T 6 stop_D6x25 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 178 [0x3ce3bb1d30342d03,0x8ed03b03b040d0bb,0xcee7e19a2dc0d57d,0x3df7e720dcb8a194,0xd0bd8a5ce8a70704,0xaa5d69d8d2d0cb5a,0x1939f9a9712408e8,0x4500d0505edd0507,0x9032d2900b290b43,0x7e1091291902902,0x8e87e8b3d1a02131,0xd61902dbdc7e8521,0x8634926e70d06c70,0x9a9464764521599d,0x900900900937e00,0x3d02e2aa9b8a55d0,0x5bde9d8a18e11d05,0xb9d8c2d09bf9dd8d,0x1d0404039d28e26d,0x3d0f1d0f1d0b2d0f,17230]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x26 : List (List Nat) := decS stop_W 32 [0x31fc6671d3903416,0x3d67034212bd6a90,0x936ed82756ad4211,0x67a9042091da750d,0x5d21bad750d93491,0x6700d0421f965039,0x50d19967703fb199,0x21667082d2166703,0x75390d938097700a,0x269da51903292091,0x15a71903234d1608,0x607b4219c655b042,0x93e9491603427d21,0x970327996d51d653,0xad216a7c9032169b,0xc67032fb3a6703d,0xb3214b700d0341,0x16650d2d29416719,0x6031699966d4d034,0xd034166a916d3421,117]
set_option maxHeartbeats 0 in
theorem stop_I6x26 : LevelN true stop_T 6 stop_D6x26 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 145 [0x38e580d5339cc303,0xa9afd538ef2e580d,0x1949c916a316ce09,0x15f907d5b939436b,0x391ad5595f939559,0x948e29591539562d,0x95295ec29a1d5295,0xe1b45e342de2d9cf,0xe2f8d58e19727290,0x8d0c02b3d0a3d215,0xfcd495c22d020708,0x436360e29d363dad,0x7e42439478d28de9,0x8d51339ab1091195,0x4a523930bd1908d5,0x939c9039354a99d5,13234908]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x27 : List (List Nat) := decS stop_W 32 [0x4cb2650d0e0a4217,0xc770326a3a650e4d,0xd032167190d9382c,0x719dc00b38171920,0xd294217703292091,0x65064d29421750a3,0x7d294217703234d1,0x9b97507b4cb26501,0x703285d160342698,0x349166a925d34216,0x167a9393412a6a90,0xe2d42796503488d,0x15ed650342f97975,0x1671903827967032,0x7032921675029409,0x3418a670292143d5,0x421670327ed16a90,0x6703199c0d6a907b,0x329a16a90e4d421,0xd6d03421ca78b]
set_option maxHeartbeats 0 in
theorem stop_I6x27 : LevelN true stop_T 6 stop_D6x27 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 150 [0x2d7e10961615a48e,0x58da3e9cdc7d22d0,0x719727e7e1b668d8,0xe190a68e6919a2d6,0x60600c06060f7e7c,0x514a9190b6e69060,0x8ce5473947e45439,0x3b1d5353935a395a,0x6363bd03d3529cc5,0xdd4d019912161761,0x8a57275cbc9badd6,0x8e3ed78e2727539,0x60606040603dd31e,0x73909739b9749349,0x60606bdd04934909]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x28 : List (List Nat) := decS stop_W 32 [0x321a5d6500a42796,0x29a16700a216a670,0x50302d210ad7700a,0x909175021b4db8d6,0xd703821ba6539082,0x9212ad70349421e7,0x6503a0d21ca75034,0xa20916a904211d1,0x98d6703e921bb770,0x3a0d211d1770321,0x21675390d938db75,0xa503826966190329,0xb38211c702921e,0x90329a1670382796,0x1f97503a0d01d161,0x349211d175043ce2,0x9d1700d0321fc650,0x349217c75034922,0x1a750421e0eca78b,0x32794c603209194d,112]
set_option maxHeartbeats 0 in
theorem stop_I6x28 : LevelN true stop_T 6 stop_D6x28 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 164 [0xa729729ea37d0505,0x910910910912901e,0x29a4d02902984d10,0x3636290190290290,0xe7a89ca89d1d9ad0,0x58e77e65e67e8935,0x51eb8ea8e98e88e,0x914dfb2959129493,0x560d297291912976,0xd09d7db94b974519,0xda7d8a55e7282d33,0x58572520553e5b7,0x6e2792792b3d73d5,0x81e28e9edc8ef6e7,0x474694192c68d9dd,0xe9070e94586d97d0,0xce6060d8e34345b0,0x2a429e8e84e04079,9428]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x29 : List (List Nat) := decS stop_W 32 [0xb5d8217539038fb6,0x17520d033fd16503,0x21bc1c7504929209,0x6503401d103d7034,0x318999670421f99c,0x11b6032698999670,0xa90d0d3416759034,0xca83d7a90341ca67,0x65034ce279603421,0x88d216032dd2142d,0x1675d03e94217703,0x534fad1667bed032,0x91da750d93824fd7,0x7703809167190820,0x421f9600b342cc1,0xd3216700a21896a9,0x8b03209178d770ae,0x794c7703209178d7,0x382d2167570d032,0xa15ce67030a21677,809]
set_option maxHeartbeats 0 in
theorem stop_I6x29 : LevelN true stop_T 6 stop_D6x29 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 132 [0x8202020dfd94e080,0x1e1961e8983d8069,0x9121502df93a494,0x513075deb5351215,0x51965ace0ed51519,0x29042473bd040c40,0x3191cbcef8eba18d,0x8e020a3daa339339,0x16014930190cb859,0x910910910916909,0x9e76b909b909c5d1,0x97f939f937069780,0x290ccef92959f92,41]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x30 : List (List Nat) := decS stop_W 32 [0x42b217703eb11a67,0x670313a1a673bd03,0x9161d7190292091,0x19032161d6719032,0x10c1a7a939031ab6,0x6703421f99c77032,0xaa319966703b2d21,0x81d6703e921e0d77,0x503491c0d68b0321,0x4958d267032181d6,0xd78b0320911a7503,0x3419b7703c2d21e0,0xe1600d034166700b,0x190380916753426c,0x91da7504091da67,0x8a75029427967082,0x3a0d21f9770329a1,0xf9b97a903410c650,0x65034921f9770421,0x2d4279650311b30e,1282]
set_option maxHeartbeats 0 in
theorem stop_I6x30 : LevelN true stop_T 6 stop_D6x30 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 115 [0x1d0919950d8d9dce,0x1e21a9b2adc9d1b6,0xe6e1972d63d071dd,0xdc8d9bd1d088eb7e,0xa8e0aa0238dc8e16,0xb9676939535351a2,0x361d8e6159fc5858,0x998009e136476439,0x393830d830db9769,0xa3d20dc99b8515a1,0x934086d40ece4020,0xe8e4042a43636414,64]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x31 : List (List Nat) := decS stop_W 25 [0x6980d65034198d67,0x75034f0e167c9021,0xd2b21750302d212a,0x302d2b2173bd0302,0x55d7190d932db670,0xd0382091750382fb,0xd71920d032091709,0x20911a71903216aa,0x1d77029209161903,0x3211a6770320916,0x5a677032161d6719,0x900b3419b7529421,0x3216503268d4c61,0x7032ed31d2177eed,0x1e0e653934cb12a7,0x95a903476d165042,41494]
set_option maxHeartbeats 0 in
theorem stop_I6x31 : LevelN true stop_T 6 stop_D6x31 := levelStep_fast (nl := 375) (nx := stop_X5) (decH stop_P6 122 [0xb4d94d121712d7d8,0x90defce24e03da92,0x8a2e1c0e19d50d8d,0x1091092cd19d1f8e,0xdb0952d33d1c3d09,0xcfd8902010ad0d21,0xe02b0d89db8e057d,0x8e71acb1b20d1bb1,0x736e19083d7041d6,0x8e1b95d59dcb81d0,0xd1de1a527020d027,0x6082b830d0a5d67,0x9ccac374676462a6,0x14dc5d5975973933,489685]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6 : List (List Nat) := (((((stop_D6x0 ++ stop_D6x1) ++ (stop_D6x2 ++ stop_D6x3)) ++ ((stop_D6x4 ++ stop_D6x5) ++ (stop_D6x6 ++ stop_D6x7))) ++ (((stop_D6x8 ++ stop_D6x9) ++ (stop_D6x10 ++ stop_D6x11)) ++ ((stop_D6x12 ++ stop_D6x13) ++ (stop_D6x14 ++ stop_D6x15)))) ++ ((((stop_D6x16 ++ stop_D6x17) ++ (stop_D6x18 ++ stop_D6x19)) ++ ((stop_D6x20 ++ stop_D6x21) ++ (stop_D6x22 ++ stop_D6x23))) ++ (((stop_D6x24 ++ stop_D6x25) ++ (stop_D6x26 ++ stop_D6x27)) ++ ((stop_D6x28 ++ stop_D6x29) ++ (stop_D6x30 ++ stop_D6x31)))))
theorem stop_I6 : LevelN true stop_T 6 stop_D6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I6x0 stop_I6x1) (LevelN_append stop_I6x2 stop_I6x3)) (LevelN_append (LevelN_append stop_I6x4 stop_I6x5) (LevelN_append stop_I6x6 stop_I6x7))) (LevelN_append (LevelN_append (LevelN_append stop_I6x8 stop_I6x9) (LevelN_append stop_I6x10 stop_I6x11)) (LevelN_append (LevelN_append stop_I6x12 stop_I6x13) (LevelN_append stop_I6x14 stop_I6x15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I6x16 stop_I6x17) (LevelN_append stop_I6x18 stop_I6x19)) (LevelN_append (LevelN_append stop_I6x20 stop_I6x21) (LevelN_append stop_I6x22 stop_I6x23))) (LevelN_append (LevelN_append (LevelN_append stop_I6x24 stop_I6x25) (LevelN_append stop_I6x26 stop_I6x27)) (LevelN_append (LevelN_append stop_I6x28 stop_I6x29) (LevelN_append stop_I6x30 stop_I6x31)))))
def stop_X6 := toC16 stop_D6
set_option maxHeartbeats 0 in
theorem stop_N6 : 1017 = stop_D6.length := by decide +kernel
def stop_P7 : List (List Nat) := [[1,0,9,2,13,8,4,7,5,3,14,6,11,10,23,21],[12,19,22,18,26,15,32,17,36,44,34,40,39,48,52,46],[42,27,51,64,56,58,93,53,24,25,20,54,50,60,31,29],[62,16,28,43,49,75,57,73,101,89,83,81,68,133,84,69],[38,82,55,103,71,33,76,109,149,135,94,30,117,142,136,100],[128,132,118,120,198,225,87,134,35,108,125,152,72,90,99,121],[86,185,45,59,173,47,195,206,177,85,79,188,61,186,201,65],[148,612,141,200,860,91,169,179,252,664,119,97,112,223,138,1499],[1136,214,116,111,199,192,348,352,1553,1556,567,67,983,775,819,1531],[1295,901,196,256,251,868,1521,722,1172,1173,1083,951,1225,266,1555,1557],[1179,163,913,191,1262,1436,1532,122,226,506,248,212,224,1466,1399,1485],[221,698,288,969,953,154,923,565,584,580,630,631,611,671,943,1444],[921,559,662,237,609,665,656,641,881,1468,1020,1359,976,743,666,1188],[649,761,768,347,796,1275,1382,764,1181,257,693,989,690,1259,681,1395],[895,1433,805,273,637,711,1092,725,1561,758,1321,767,1110,902,792,633],[682,956,1505,650,1132,1478,1090,541,877,1039,1141,1013,932,1129,1526,1256],[37,740,742,1337,597,845,229,219,1103,1510,1512,981,960,1334,1464,1288],[694,1434,1212,1388,1489,1439,1087,1084,1277,1383,1429,110,399,1406,1488,1088],[554,1070,719,336,663,1164,1408,492,1235,167,1063,836,972,160,930,724],[604,622,1303,948,1007,1263,647,941,840,657,977,406,320,607,608,578],[1154,1139,924,1448,980,126,1362,1449,886,625,854,1119,560,1345,1458,1467],[813,1023,755,1311,328,959,602,942,896,920,213,1344,965,571,869,1442],[887,610,1290,627,955,1162,628,834,635,931,615,1051,1502,616,918,880],[898,658,807,1044,596,789,790,1187,791,1289,817,818,1265,1498,632,734],[938,861,1038,1538,1247,1264,797,995,1204,801,1314,1205,998,804,882,1527],[1180,731,146,1313,1365,996,638,963,866,760,1085,1402,1298,809,966,1006],[870,1086,1392,852,601,691,839,736,772,753,1098,1284,1508,1394,1142,639],[867,749,986,1040,713,410,1161,566,321,929,944,808,933,723,738,153],[843,1074,685,1104,1222,393,1028,1031,914,696,299,893,973,699,700,783],[784,785,343,341,1418,779,70,621,750,1350,1516,916,1258,1430,1124,1093],[1487,1077,884,1215,979,1326,1396,168,844,952,927,710,745,718,1250,1243],[538,1182,970,1167,1352,875,858,778,891,917,899,806,788,1278,1517,1001],[184,1462,1548,1452,1266,1513,1047,747,863,1065,617,765,1042,707,1404,1551],[876,553,1486,1426,1253,847,1361,773,1514,1515,1240,603,1520,1228,1535,262],[427,1565,925,1056,1009,992,1010,1463,1340,1342,1244,1373,1411,1079,855,857],[1159,1160,1026,1372,874,127,1356,732,1185,143,1307,1416,1310,1267,1127,1377],[509,1563,832,1397,1113,1519,1354,131,1533,1336,533,1523,1300,271,1368,532],[1391,1412,1323,1118,113,1316,1420,1554,1296,1052,1151,350,1174,267,1213,1169],[1437,1158,1176,1076,432,1511,1358,1320,1529,1252,1308,1459,1537,1214,1407,1415],[1425,442,489,1309,490,733,599,774,652,971,1015,550,600,551,859,1016],[598,759,1130,1558,613,673,1477,561,1450,595,1482,825,1440,1231,1330,564],[1123,1432,815,1287,1364,577,717,1012,1126,1435,909,1236,802,940,454,1355],[156,620,367,1474,1069,590,727,1360,1506,591,573,574,618,1455,556,366],[563,1460,276,593,950,709,640,1150,1522,1343,1299,964,1524,660,1193,1476],[1347,1008,623,1545,816,820,669,777,1011,1029,835,892,984,654,974,683],[919,1549,557,1229,1114,382,715,903,990,1495,646,416,1202,1386,1497,98],[1106,982,1248,668,1025,1251,744,493,1378,1500,543,1454,828,1403,1492,420],[1024,575,518,576,629,305,1203,798,1272,994,800,1273,210,862,1017,1059],[585,1054,730,482,1091,1109,703,704,1022,729,1175,583,1446,708,400,680],[889,1144,626,737,648,716,614,1518,1346,1254,439,1027,1048,1032,1269,449],[1145,1206,803,726,1198,684,686,1005,888,1061,1033,1146,1191,230,1534,746],[1341,373,1197,766,353,679,935,795,346,1137,728,1064,987,810,771,831],[993,1125,695,1398,1255,588,1140,833,958,781,841,739,1484,961,962,776],[1333,721,853,1400,757,1019,114,1245,827,670,782,505,1152,569,1153,1221],[1332,907,756,1312,1194,1067,985,123,975,1116,769,570,1504,1004,871,430],[1260,1261,1348,926,1566,1543,754,1036,634,579,879,558,1002,235,323,1041],[954,1148,842,900,1552,642,645,270,799,1190,104,661,687,587,1542,885],[456,41,763,1000,586,873,823,697,1034,890,1168,555,826,372,1156,202],[1490,1409,1066,1389,1050,1095,1072,1138,1507,1393,1451,552,1210,1380,1227,1094],[1241,1096,1246,1461,1233,1480,1108,1239,1369,702,1374,1216,1381,1371,1135,1257],[1428,1117,741,1101,1121,1327,1410,1525,359,1405,1413,1494,1536,1319,720,1157],[1186,1060,1165,1166,1423,1427,434,203,1270,1207,1293,1014,651,1481,1335,453],[1469,1071,1133,1073,1539,1134,216,1184,1242,1483,1472,1456,1199,1547,1058,1268],[1223,1107,1226,1562,1306,1178,1471,1099,1274,1387,1317,1177,1105,1318,1431,1493],[74,1315,1237,928,1370,1445,374,1057,1046,1075,1053,1564,1328,1447,1305,1530],[424,540,1501,1441,194,1149,542,433,514,1286,1331,1376,850,1338,536,1443],[1100,502,1322,1457,1417,1363,510,428,345,1128,1503,423,365,1285,1238,1294],[1192,1390,421,1357,539,459,1220,624,488,1297,369,1349,479,234,170,1419],[851,1224,822,1171,1147,1196,231,562,838,864,249,258,910,1035,830,1043],[752,644,1120,1201,592,701,286,290,1218,659,676,63,261,1219,1163,499],[1111,672,786,883,674,770,714,1324,794,1049,568,762,96,688,968,1232],[849,1329,1546,1208,675,544,636,780,824,967,949,936,1189,787,922,171],[269,678,92,846,1281,1062,1081,1082,957,999,516,204,287,814,1037,172],[946,1540,872,1089,751,606,469,821,105,1030,915,1550,653,939,894,1112],[511,1301,279,988,263,906,1195,1003,945,259,483,581,1280,978,277,897],[441,265,793,500,905,667,1143,1055,1021,705,437,278,220,1325,706,947],[1230,837,236,908,605,1292,1351,1422,1097,1304,1424,1068,462,655,1183,735],[1384,1102,1279,1401,572,1302,1283,1414,300,396,677,1496,692,589,1234,1291],[1453,1271,1465,1209,1421,1560,1276,1211,501,811,712,1379,1018,1559,865,829],[1473,1200,1282,1045,594,1249,1366,1438,643,689,1528,904,1080,1155,1078,1541],[1217,164,88,1353,425,66,1470,1131,1375,1385,378,418,1479,161,158,377],[1544,911,504,1475,1491,812,1509,247,619,997,77,748,582,878,503,1367],[1170,1339,524,496,461,197,165,991,934,1122,937,912,1115,848,856]]
def stop_D7x0 : List (List Nat) := decS stop_W 32 [0x8cd2175034147d67,0x65034282e175ac03,0xb382175092e821,0x15a719038211c719,0x8190294216502942,0x42186d7703421896,0x65035d3420918503,0x34297d177034279,0x10ad8503a2e42177,0x342ec11a850342b2,0x1ab71903421bc750,0x63d4218a8a903209,0x1b97703b0d216503,0xc93431d217507b42,0x1850b2e349209185,0x21bb750b1d349209,0xa8703429cd6503e9,0x342b21750342b211,0x2e750345d42175c9,0xac0342797503421c,0x5038204d65]
set_option maxHeartbeats 0 in
theorem stop_I7x0 : LevelN true stop_T 7 stop_D7x0 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 433 [0x9939992c8b2c992c,0x203c0bdd992c0c2c,0x236d279279252526,0x303030303a20f36d,0xf6b20f195190530,0xde20fd20f6b20fc2,0xf8f1f7f1f6f1f1cd,0x30f6f20faf1f9f1,0x7575ddd67ddd130f,0x1f1fddedd46d46d6,0xedd46d657560edbf,0x30f330f6edd230f6,0xed730f630f530f4,0x6d7cf1f11ed746d6,0x30f830f7df1f7095,0x6756db30f09a30f9,0x6767673ed12ed767,0x85ed3a2348da64ed,0x82911d66d826edf9,0x82911d8e9879811d,0xed691b912791c30f,0x30f3b4d30f3c3a27,0xc3a8edef1f4da24e,0x23bbedc2daed9ed3,0x624242432433b43b,0x5b39432424794094,0xf579639e9c939639,0xc939209040f39f30,0x176d161741dedced,0x76d14002fff1f157,0xf176d176d161102f,0x86d0ba240f202140,0x7909bc904a0eed5a,0xfed175340f6ac39b,0xa3967575676565ed,0xbc39ea48939bc39e,0xfd7999150fd15151,0x49991fd1495b9911,0x80440f96d801980,0x2fd464c2120ca96d,0xd264c64cc0d4c3fd,0xfd4c64c64c23fd2f,0x7917937964c2fd23,0xd90da6d1314fd31,0x39539202f65fd31d,0x395639579396540f,0x539539509395395,0x40f740f640f203c2,0xf10c2d3940f03b8,0x6b6dab62fa7260a4,26400]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x1 : List (List Nat) := decS stop_W 32 [0x3827965038287d6,0x421650d2d8292175,0x7503279ab6f1d029,0x3421898503218abb,0x903420911a8530d0,0x1a68abd590341675,0x34255d175903421,0x11ad7503d2e42175,0xd03421acd850342,0xd217503421e2e753,0x50349217c75034bc,0x794c6a903ccd4217,0x9c70342142d65032,0x903216a770d03421,0x9cd77c90329a177c,0xac034211a8703421,0x321bb750382f3d65,0x590342091ca850d9,0x91871d5903420918,0x3420918195903420,0x5f2e034217f9d590]
set_option maxHeartbeats 0 in
theorem stop_I7x1 : LevelN true stop_T 7 stop_D7x1 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 423 [0xab09890508900905,0xfe3d02a3ab5b4b3,0xf2ad40fc40fabb4,0xe3d050ff40f303e4,0x7150f17e3d6fd2a0,0x7402f302f250f171,0x9d2d09450f1350f,0x4044b3c4bab3c4b,0x50f0804b650f550f,0xca3ca3ca3ca3ca35,0xf3d6917171752a0,0x70a00a750f00a00a,0x90d0690d0cc004d1,0x90d0600b890e9790,0xa093969093969090,0x52522a6929c6d692,0x5165151525092652,0x2b7fd02b0850f151,0x950fa50f20950f02,0x908959b50f1906a0,0x3c45919591959195,0xf702f602f502f4ab,0xba02f52d0902f802,0x52d0d50f4c50f04a,0xd060ff50f0abe50f,0xde0d62b92b02f652,0x6e0d632e2d321de2,0x6de0d6e0d2b92b92,0x85910d810d821d2d,0x35735913810d810d,0x8fd160f363593759,0x937bfd37afd359fd,0x60f18fd59cfd5915,0x8a15961591591592,0xd597aefddfd59659,0x9464c0d449b941ff,0x4c0d4c0d4c0d4097,0x4c0d4c0d4c464c0d,0x46464c464c0d4c0d,0x379e900e37937926,0x2192790792019219,0xcae6d31902019020,0x910ec932930329,0xc11c4131da969f6d,0xc02f101c11c414a1,0xd41d02fd9360f1c,0xe9868798060e02f2,0x80b868798798e98]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x2 : List (List Nat) := decS stop_W 32 [0x21650363d4212ad8,0x7c903209177037bd,0xd4217c7703421797,0xcd770384d2165041,0xe94213ad7703421d,0x916750381db6750,0x1ab6503214c65038,0x70321ab9c65041d2,0x20912a870421f989,0x750342ecd1759034,0xf3d199750342103e,0x6503492113e75032,0x703492168b034921,0x194d750349421ca8,0x50342797c7034209,0x9a1fa7503216afa7,0xd1770342cc175032,0x3421c0d7703424a,0x342167034223e177,0x50342b212a865d0]
set_option maxHeartbeats 0 in
theorem stop_I7x2 : LevelN true stop_T 7 stop_D7x2 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 523 [0x509560f0460f0979,0x60f3596565653a56,0xe14d20e59660f596,0x9635924d59097a30,0xe5940e7a598a4a5,0x9464094da4da44a5,0xa464094da4da4097,0x4da4da3c60e4da4d,0x343760f07d4da4da,0x9693969390939694,0x960f860f63a69390,0xaa60f6359960f3bc,0xbc80e6bc609670e3,0x464f2d4f2d46bc59,0xd4f2d4f02f840979,0x6464f2d4f2d464f2,0x939c946464b60f3a,0x9900939093909c90,0x9917d0c991990997,0xc90e990c99c60f0,0xd490b0e0a0e99099,0xd27db0e034d99003,0x13d613d664d54d44,0x925637dca0abe6d,0x1981921982ece0d2,0x2ec2e0d2ece0dec8,0xed0ec0e475402020,0xea43d60f454545e0,0xfa257d6947d09f0e,0xfa2fa2fa2facc2cc,0x4b369269269e60f2,0x61921926a26a0303,0x2df60f62126a26a2,0x12f63262d362d36,0x601e070f2121267d,0xa50f2270f6ba170f,0x37a11e370f621326,0xa2691d470f63211e,0x67a609677d21e217,0x914914967a27a31e,0xfa0d87d49a0d41e4,0x12f424a20b24a112,0x312f24a51e570f22,0xb088903b0670f209,0xb126303097d37303,0x2121212012122b22,0x1212126172d172d1,0x4a7d464212121616,0x79409a7d464a7d46,0x770f64a7d48412f4,0x925262526464870f,0x212092092561e250,0x121212614a14a121,0xc195c21212121616,0xf5a391971e5c196,0x9a70f23d41d1997,0x9970f39]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x3 : List (List Nat) := decS stop_W 32 [0x21db6850333e4217,0xc6a9038209175038,0x8b7d038216038219,0x342165038209199,0xc0d7fcd034216f1d,0x42189c7d750321ab,0x6b187c9032189703,0x3492091759034209,0x2165903429a17590,0x342fb55d18d7d034,0xd753903e94199850,0x32181d6503cb210d,0x9a4d178b03421650,0x167041d421650320,0x34290d177060d42,0x253e177043e42167,0xd67034263e177034,0x9342174d77032147,0xd421750321b4d65c,0xd9326d8275ac0e2,5]
set_option maxHeartbeats 0 in
theorem stop_I7x3 : LevelN true stop_T 7 stop_D7x3 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 480 [0x9793961939793496,0x39e9793963963963,0xf1ab7d070639196,0xa1e49091e1081eb7,0xd70fc70f019127d0,0xfe70f051d0b1e5a,0x19ec19512fc1ef7,0xab19d1eec019ec19,0xf1080f7e1e10d019,0x9f1e017c7d197180,0x80f1280f774d3179,0x9197193971971973,0x900900900900900,0xf89480f10d893989,0x213398939680f580,0x12e3232302e53793,0x920d03532e3522e,0x7d0920d0952e42e0,0xcbe7d0a90a1d20dd,0xf612f0191010e6a0,0xcb131712f62e0780,0x91cb1c91691191a9,0x9008d1cbf7d16911,0x812f190890890ba1,0xa1972e5c020219ba,0x32c729880f19020b,0x18df939980f30389,0xf404040404682e4,0xd2912f6a26db8aa8,0x80f0202db2a12fb1,0x212b1d020b1d92eb,0xf63262d3eb62dba6,0x4d28d21eb26bab12,0x6eb238d6ba6ba68,0x560407a0582e07a,0xfe12fd12fc12f05,0xd80fc80f057a0c8,0xe80f0965a2e093a5,0x52625209609f80f1,0x2096520925252092,0x1449464846409609,0x6464098479409464,0x1818149181846464,0xd68186181818615b,0xd3a090f6563a670,0x3633d533d5bdd3a7,0x64b6b2e1351b31b,0x602902961960303,0x190f252840f06029,0x390f290f2290f22a,0x53795353c2efb535,0x5590f490f3793]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x4 : List (List Nat) := decS stop_W 32 [0x52d821650d982926,0x2c216503814d2650,0xdd85082091da7503,0x3825ad1750382161,0x1da7503821c0d750,0x5038273d17539042,0x342cc175034215a7,0x750321d4218a8190,0x426b16850421f9b9,0x70342091e7d75903,0x209180d770340916,0xbb750327996d6504,0x3411b675032dd21,0x53d7503476d1b975,0x34213dd7503216a,0xd21750302d2b2175,0x591d0342175034f7,0x8216503820940d18,0x165038213b75041d,0x50382e1d65062d82]
set_option maxHeartbeats 0 in
theorem stop_I7x4 : LevelN true stop_T 7 stop_D7x4 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 436 [0xf0903ef2ee2ed2e5,0x690f09790f509690,0xf195b70f1890f509,0x923efb13e5195990,0xdb098909c9509890,0x8d06a058d648ddb6,0xdcd9678d6a0634d6,0x90f71a54dd943dd9,0x70f53d17b90f191a,0x43e54d33e153d19f,0xf12f1a63e53e753d,0x910d90f1c90f081e,0xe90f050101017910,0x22f12a15e90f050,0x17973e12af90f12a,0x1f9101191611a16,0x9739710101f91091,0x4d14153973970973,0x3e17156194d172d9,0xf194d194d1693e8,0x30e9122f0790200a,0x91a0fa3e01a0f04,0x222f0b01c88d0c90,0xf322f780f2a0f01c,0x87c49806920d03a0,0x7d49882d63d4998d,0x9d95973d84d84987,0x9659195979259625,0xd0404023c2ab3c25,0x20a4d02024a0fa4,0x8385a0f198198a4d,0xa0f813d86a0f422f,0x8086819819b98196,0x622f80522f808080,0x4097d47420202080,0x560b395395395640,0xdb3e39db39539539,0x9b4d39f30f6a3990,0xf3822f722fb4d391,0x9167a0f131b4d922,0x9610b1791391791e,0x92d1b9a0f68a0f13,0x61b61b11b499a0f6,0x1961b6791be9aa0f,0x615151dba0f10510,0x57091095105c3e1,0x7ca0f7a8dd3ea22f,0xfa0fa8dea0fda0f5,0xf1951b0f10b0f575,0x4ef3ee3e51952b0,0x8909c9509890914e,9]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x5 : List (List Nat) := decS stop_W 32 [0xa82165038290d17,0x421619060d421650,0x59034212a6871d03,0x186d85034963d217,0x3421f2d650342fb,0x42168703c2d42168,0x50429a180d7703e9,0xda6756ad04e3d217,0x75038212d1750821,0x90d1ab750421b9da,0x6539034156d75032,0x9034091753903491,0x16850321bb2a7a93,0x938253d77034250d,0x16503240d1fa750d,0x3418ab96850324d2,0xcb9750373e421750,0x34210c898503410,0x942175032fb1fa77,0x73903211a7525d0e,0x53900a4217]
set_option maxHeartbeats 0 in
theorem stop_I7x5 : LevelN true stop_T 7 stop_D7x5 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 421 [0xe56196079053b0f5,0x9544e134e50b8d24,0x4b0f56565195c8d1,0x6c1906565655b0f1,0x9c4dd8d05a0d7d19,0xd0c90091947d5a01,0x92460f6a28c22be8,0x6b0f57890261921,0xa419459197b0f892,0x90596c40459b22f5,0x454e8b0f05905945,0x4e09059059419419,0xd4d9a9b0f74e8796,0x21212121284ef8d8,0x5ffd121611912161,0x54d1ac22f539541d,0xd1a9c1a94e1717d9,0x94ea4e154d991aa2,0x707ab0f060707b4e,0xb0fab0f70c4ebb0f,0x52d4e1ea1d91ea1c,0xb0f1e4e22b202092,0xb80f268d120202d,0x1215e83d2b05ef4e,0xe0070f83d2b22b12,0x8c2b83d2b035e225,0x5e45e20592b83d2b,0x90259eb0f75e65e5,0x85e037d802980385,0xf492c849346b8ca8,0xffb395ef90c0ffb0,0x5353793537953d90,0xb2020d22f2023053,0x209da5e1c0f0202d,0x20f22f09d2e22f6a,0x30363029b5e09d0,0x20c5e2630b30303,0xd0ee5e2d5e421202,0x983980304b2c0f34,0x9d19a16919a19a8c,0xdf5e9ed131691691,0xa1c1d19a16919a29,0x1316916981291618,0x6e11917918183c0f,0x8132f032f1691690,1151337]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x6 : List (List Nat) := decS stop_W 32 [0xd175390342e1d18,0x7c90321675390349,0x209185038240d168,0x50320915c75032c8,0x340918503091ab67,0x74a03428975390d9,0x4218975038c410c7,0xd759083e4216707b,0x32c4d16504217cd3,0xad650341b9c0d750,0x4213ad2a7504213,0xc167503213ab4d75,0x3240d153d75034e,0x996750382091db85,0x8503841b96850381,0x2167d753903421f9,0x59032091fc759034,0xd342603421b932d7,0x5032104ddb759036,0x34217503e9494218,0x34209193e8a970d0,2704]
set_option maxHeartbeats 0 in
theorem stop_I7x6 : LevelN true stop_T 7 stop_D7x6 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 385 [0x340690208469f3e2,0x24e294c0f894c969,0x386986982916e808,0x59f95909f9595c0f,0xe595c0f5939d8596,0x6ef9849d598e4d26,0xf1990105846e593,0xd0994956e1061d6c,0xfa90f7c0fd1d1759,0xd1dc1ed9232f8c0,0x9c0f071d332f659d,0x80cc0d70f71d057,0x9d66e86d808a5e08,0x4241b086e76ef4e6,0x5e96e32324243247,0x474747409747a6ee,0x69196943743ac0f,0x93969b6e39691969,0x2ca026096939096,0x1d2ca432f213de1d,0xd020e1d0202532fe,0x29c90202020202e1,0xe2979c9c6e792939,0x92909c909c6e79c6,0x303030309c909290,0xf50202020202c5e0,0x17c7d10505010bc0,0x17990cc0f890fd90,0x991990995990d6e3,0xf9990c9909917d0c,0x9d2e6ef4d990990c,0x805d20d4e07ef6e7,0xf0989dc939092939,0x190ec0f09c939dc0,0xcb0190190190c905,0x99d40570a90cb190,0x4193d103a0f632f0,0x17e193d1cb109717,0x4044b44b46956905,0xd31e232327e21040,0x25aa9d38d23232a9,0x131d732f5925a25a,2441]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x7 : List (List Nat) := decS stop_W 32 [0x3d217503217996d7,0x650d9e98265c904e,0x36d38265087a292,0x18a85038216e0d85,0x4a0321bb75aa0342,0x999850b0d421f975,0x3421a6d853903418,0x1fc77aa032165aa0,0x42e1d1b985390309,0x275c9034eb168503,0x29213b7520d0d938,0x14b75087ad216508,0x50382199685038c2,0x421f975390294217,0x8590342a3e175c90,0xa80d7503e984d421,0x50357d4167504216,0x21c3e75b3e038217,0x85038c418a685034,0x16d3d8503421f9b9,0x34cb20918590342,7]
set_option maxHeartbeats 0 in
theorem stop_I7x7 : LevelN true stop_T 7 stop_D7x7 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 379 [0xa4d4040404ab4ab4,0xd0d0f404040fc0f4,0xe35832f3532b53a4,0x5932f51d0f053537,0x3d0f2d0f71d0f579,0x77976d0f5d0f4d0f,0x9058d0f6d0f7d0f,0xb9d53e0989050890,0x9bd9d0c9d9d0f1a0,0x3c9e947e9bc99bc9,0xe0e343435430309b,0xe9d40c57e9a39454,0x48198cca32f9a198,0x67e2b929b4ad0f9b,0x867e77e867e47e9a,0x80ad6bd0fad0ff9d,0x1ad87e2b99a2cd0f,0xa97e86b98b99a88a,0x69a89a09809dd0f9,0x92ad809b32f868,0x2055e8ed0f022b2,0x7a0fa6d05914e202,0xb3fd0f531aa7e39d,0x7e353c7e5b7e353f,0xfd7e71735c7e353c,0xf7a8dd32fe7ec32,0xe0f1e0f0e0f717ca,0x19519053e0fa8d2,0xb7d05b01020e32f2,0x1d4e0ff1d15d1c9d,0x7e6e0f1f1d5e0f1f,0xe91e908e1614e0ff,0x619c18e042ff32f1,0x37e0f53c93531191,0x9109103502e35339,0x27923980e210101c,0x37373732913779e9,0x99149bfd37637319,0x994999142f499949,0x208e0f078e0f070,0x3923920202020202,0x88de8dc9e9c9392,0x493ad43436b98d49,305965]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x8 : List (List Nat) := decS stop_W 32 [0x13a1a850321794c7,0x7190421da6539034,0x2091898503421d3e,0x59034216e3e87034,0x4216819590342168,0x4f3e26b17f9d5903,0x168703e942091850,0x5d342168504dd342,0xe175390341db7503,0x3903413c75034204,0x21685038216d3d85,0x903840918520d038,0x7d175c9034279753,0x9703421685390347,0x8d7520d03215bd71,0x7390382175038210,0x5d21753903294218,0x34211ad9985c9031,0x7c75390349091750,0x342091ca850421ca,0x411b6a9390341670,1283]
set_option maxHeartbeats 0 in
theorem stop_I7x8 : LevelN true stop_T 7 stop_D7x8 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 387 [0x52d40404044b44b4,0x2d9e0f4040404194,0x28e676702d619d55,0x73232323676738e1,0xe7448e7afed23a24,0xe68e242f6b434358,0xe30d0a30d0a40178,0xaae0f30d0a800a88,0x968e0342f0106b01,0x79097931e092909c,0x397ed4ad23a38d09,0x3923989b0f398398,0x8e139198e284e392,0x14925d1a8ebe0f1a,0xe0f2009390939539,0xf792020de0f1c5ec,0xad01075adb8d0ee0,0xe181a1b0fb8e63e6,0x73ef7efe0f7ade6,0xf0faed8183135d8,0x2a82a1f0f83b3c0f,0x99499482a82a8298,0xf30d998442f9984,0x7119bc0f1017f9f8,0x990700a09907171,0x60e1da9a1da1700a,0xec8e7ad25d8ad1da,0x719a151516151808,0x2f0ff1d81618a1aa,0xf1e9c8e6792a1291,0x2b01962a1e98542,0xb9190190190d8e19,0xee8e203f0f29b929,0x920245e83d4f0ff8,0x9693909693969396,0xd490941e9ad49790,0x6e019e809e100987,0xb0f59d8d105c29e8,0xf28d15c81018188,0x1595c049e839e05f,0x42f805c85c642f59,0xda42f942f842f207,0x9e859ee6e0b42f45,0xe879e45db5e76e06,0x5d08045da9e99e89,4]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x9 : List (List Nat) := decS stop_W 32 [0x28ad165390349a17,0xdd75042180d67034,0x2920918504e3d213,0x4d17503826a65038,0x3420918a8503823,0x287d67034218a687,0x1759034279659034,0x3492175c90363d2,0x503420919ad8570d,0x3421750b1d342797,0x756ad034217514e0,0xe034217524e03421,0xb6ac0342144d7534,0x193903821750382f,0x3421719038420918,0x750324d2091755b0,0xe0342175390421f9,0x21755dd034217544,0xd0e9421756dd034,0x17530d041d421753,0x570d041d42]
set_option maxHeartbeats 0 in
theorem stop_I7x9 : LevelN true stop_T 7 stop_D7x9 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 418 [0xf0f592b159121591,0x19459c9eb9e11916,0xdc42f419459ec40,0x590594190594041,0x5905904194194194,0x9539585981a8591a,0x991d5395395d42f3,0x9090e42f09dcd2ed,0x7f0f091909d90971,0xf13d9ed951d8f0f0,0x57567d8e357569f0,0xe9e6757566ad1aad,0x17109161e9efd0f1,0xf1063e161191710,0x9355d49709709af,0xd65d490973097093,0xf3a1d695690569ba,0x1dc2d302a9e0f0d0,0xf0f07d343032a34a,0xfc302a3fcf9e2a0b,0x2901960d0d290790,0x912192626a26a26a,0xc13c13cf0f091fd4,0x9595595595181393,0xb7c1b51b541d5597,0x92952952951b0b1,0xa40f036d20095295,0x390f2df0f19a20f2,0x7567f42fef0f210d,0x7d57566b0f3880f5,0x7575617db7dcad1c,0xa050f1da0ae1da16,0xae3ae2ae1ae8ad1d,0x1717151516175ae4,0x7174acb16052f1aa,0x728e2ed1c152f171,0x9709297ff0f09729,0x1f6a25b2a5e020,0x9101f02240f09d2,0xdad0c90c90c90090,0x1f03009009ead57e,0xead0ead0ead6ae20,0x929692952969301f,0xf092969401f19296,0x9092969296929501,0x29092969b6e29092,0x2969290929692969,105]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x10 : List (List Nat) := decS stop_W 32 [0xd42175034217dd68,0xd032f3d17570d0c2,0x17503820915c8520,0x3418a99819034209,0x5390340918a85390,0x189bb753907b4217,0x1759034091675032,0x34cb21771d034209,0x4d8504290d17c770,0x21b94b85034211a7,0x971903821b975038,0x2091998703b0d218,0x65c9038c16759034,0x54e4279773903199,0xb7570d0342797503,0x6cd17c75064e321b,0xc770321b91a75042,0x3421c1d77034213,0x167d7503874e2177,0x503218918d750382,0xd421687034210c7,20539]
set_option maxHeartbeats 0 in
theorem stop_I7x10 : LevelN true stop_T 7 stop_D7x10 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 436 [0x69fb0f3949398398,0x404b6e2909290929,0xd252f4040474097d,0x1f71dc70f59d071,0x82d4a7b701fb90f6,0x3e1575cb6fadcbaa,0x52f452f352f6b2d8,0xdcb82d35d174dcb5,0x9801f4b0f1c14df3,0xc9029eb5e05e0bd0,0x1f09a7ae09a1bd0,0xe07ae09a0c6d09a9,0x3901fca393a01f7a,0x39339339201fdc0f,0xa0e7d0a0a907c03,0xc4d0a975d82d0c4d,0xc0f6d5a099d40191,0x4247b42652fb2d01,0x94094698d8ae347b,0x7920434094647b47,0xaae085d1b01f9ae3,0xb1571716140d1bae,0x2bd140dcae140d17,0x5e14baefaeeaedae,0xac4e0e54a6e7474d,0x1714343c01f4ac4,0x274d752f1710c0be,0xd11beb9202028c20,0x4db981b91b91b925,0xf0bd9ad01f3a83a2,0xe895d183ae9d8d01,0xac1d8183a9a18d2b,0x4ab404043a8a3a83,0x50f8852f4c2d4040,0xb829e01f808403bf,0xab9ca8ca8ca83b83,0x693969396919868c,0x691bc10939096939,0x1d1bc16931bc1bc1,0x930936233bd3be19,0x3232309363230937,0x2323230979363792,0x1907076107070323,0x3190f9190190f905,0x11f011f3f01fca39,0x792aa23393393391,0x4be2aa4620979262,0x239239239a95be23,388409]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x11 : List (List Nat) := decS stop_W 32 [0x216c9d8590349216,0x59034273d1759034,0x21c0d7590342cc17,0x5903428dd1759034,0xd42185aa03e94218,0xd034cb2175aa03b6,0x1750b1d340916871,0x340911a88b034209,0x70342091d9d85390,0x2db7703420918bd8,0x508292091750d938,0x21b97539038214b8,0x1655b02942177038,0x341606d759041d42,0x65903421606d8590,0xa421659084e421,0xd1759060d421659,0x9a2d342175903429,0x9178b0349209175c,0x34091ca87034920,0x17034217951d7539,0x5c9041d42]
set_option maxHeartbeats 0 in
theorem stop_I7x11 : LevelN true stop_T 7 stop_D7x11 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 380 [0x5e06a052e19db190,0xd19f0e6a019e7d1,0xc910910952f20d12,0x1c91091211f10101,0x501211f194d88e10,0x10911c1569050690,0x911c68e11911c1c9,0x1f311ff0d8f997e3,0x40511f098dd0f41,0x40a80f419406be4,0xd262d320a147c404,0xba2684da52fb2d4b,0x1a95bd24a287deb2,0x1b52fbb1bb29d99e,0x38181598181bb1bb,0xf3537be3537be535,0xe390e8be5711f611,0xca3d2d0fdc7be59b,0xfd7ec52f79c44dd,0xf12d17601f1917c,0xd944dabe112d19e7,0xe12da11f911f811f,0x3d1607bb0f0cbebb,0x55ae67dbe0f40f7b,0x15bc516140d11967,0x79d2bd140d1bc17b,0x11fb11f712fbeebe,0xd11f0970ce1d52fc,0xd69569056956d56d,0x1f00ae11f30d0a30,0xa30d0a30d0a1f1,0x196901078ee11f6b,0x1ce6919691969069,0x91969c8d19692ce1,0x691969ae0f1360f6,0x905e8d16e690c905,0xd3215153ce151516,0x1ee52f62e021f262,0xf52f221f121f2ba0,0xd211e32a9321f51e,0xa27a77d421ffad3a,0xad251e4a263241e7,0x75e521ff8e804a9,0xc0f404621f4621f4,0x650fb40f4040419f,0x715a2e1515104040,21]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x12 : List (List Nat) := decS stop_W 32 [0x91a68539030a4218,0x703416b9d750341b,0x342897c90321696,0x85ac03e2d42185ac,0x214b6520d0382091,0x1d70342698961903,0xd342091850320918,0x7034217c9c7a90b1,0x30a2177c903e921,0xd8539034893a77c9,0x161d685038209161,0x75029421b9750382,0xb0d42177c94a0321,0x7390342132d7507b,0x32192d77aa032199,0x8197034209187c90,0x219c75c9393e9421,0x93e9421b980394e4,0xa85030a421d1d85c,0x9421b9850382091c,0x18a7703214b65032,8163378]
set_option maxHeartbeats 0 in
theorem stop_I7x12 : LevelN true stop_T 7 stop_D7x12 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 448 [0x9f94ce19f90f0f69,0x99e1969f92969f92,0x870f8098993bd392,0x8998998998062f99,0x2eac8aac8a899899,0xe09709721f160f1,0x6bd821f260f5ce83,0x1fa21f097809921f,0x7bd239c21f7098b2,0x2a02ad21f09740f2,0x1b01f71aaddf0f09,0x6cb0f7d90b0f6ce3,0x5ae7cee21f7162f7,0x7031f6f21fbae8ce,0x131f44c0ed6ddd75,0xac0f754cc01f2c0f,0x58e5759ce4cd60f5,0x757512ebce4cace8,0xdbcce0205b2db202,0x1fb1d0231f6a92e0,0x8acf0f149ba0a033,0x21d021d021d00b80,0xce9bd8bd79559150,0x579579095795d4dd,0xce6dfd5795591509,0x796579579565795e,0x717a20207bd06565,0xcf917fce3171dc71,0x1e9262f122d10de9,0x7e122d431f22d1dc,0x323531ffbe1431f0,0x72631de257252abd,0x474a6e3743437473,0xf0f1fc362f1fc1fc,0x7171691696172deb,0xb92b92b92b92101d,0x3de2631f63276262,0x628a62720962723a,0x60fd4de13ce25151,0x14a15151515850f1,0xf1c462f1494a14a,0xaf98bdc9e3977ae8,0x598fa89819819872,0x212121ea9bd28198,0xd0790731fece2121,0x9ea121209b1e05bb,0xf785d1ebeea22d2e,0x3268786278a76831,0xe730930937373737,0x37309370935d]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x13 : List (List Nat) := decS stop_W 32 [0x421898508c421f97,0x342091c9d85aa03,0xc0d7503a4e416759,0x4255d19985038c41,0xe7aa0342128d7503,0x41b97c67503421b4,0x93a76bd703416753,0x38216aad8703428,0x1a68503820911a85,0x5903419967503821,0x1d659034209106d8,0x503c4e4217034215,0x49416750321d4167,0x918a9034217c7503,0x216ad1d88b703420,0x7500a421d1d75034,0x34eb16750342b16,0x96b18703413a677,0x85032c2091750382,0x38108d6503829216,0x503829a1750]
set_option maxHeartbeats 0 in
theorem stop_I7x13 : LevelN true stop_T 7 stop_D7x13 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 375 [0x1f9a393395339535,0x62f9b377e3911d93,0x8020d4120d120d15,0x202662f80808c080,0x9bb99b29b99bb920,0x819682ad198a31f3,0x1f198b98199b86de,0xde0f90f90821d851,0xd07de0f97de0f907,0x8a5d0762f0a5d0a5,0x8998b60f99899899,0x23233a3998862f99,0x61d962f1c4e32323,0x1717a17a17ab31f0,0xa004df91f9f3d09,0xc0a00a0c10a00a5,0x20d1a62ff4d0a00a,0x1920d4131dc31f01,0x19a1d19ec19019ec,0x4e2092525cbd10d0,0xa490a80a808080e,0x88c77d80a80a80a8,0xc0eb8de05c084d0a,0xa94a14a180eb0a95,0x1219fd0591202020,0x99de121612121212,0xb3e9939dbd39dbd3,0xfbd39a6d71eebd39,0xade2c3ad31faaebd,0xabdd2c3aaa3aaa3a,0x1f39d0cd2c99fbd3,0xeb5d2aa2aa2aa2e3,0x50f1cd2aa2aa99bd,0x758dcde0097013e7,0x4d02cd490abdde09,0x9d1d0bbd6a0759d3,0x2fc62fb62f0d1d01,0x91a09d3e009d1dd6,0xa0f081df2e1ac1d0,0xde1a61d041ff31fe,0x990a0700a9900a7e,0x1017a1091617a310,0x8d10b9d1611917a]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x14 : List (List Nat) := decS stop_W 32 [0x421f96a90321ab6,0x4167590342199687,0x3d4e42091850363d,0x6970342091f2d750,0x3421e4e70342091,0x1696750384d41675,0x77034216d9d80342,0x421f4e7500a421b9,0x2097704e3d216503,0x750d93826750d938,0x20912a850326d816,0x165034219dd75038,0x2091abca819c9032,0xd850d9341b968503,0x2105e759034216e0,0x870321d219975034,0x51d65390d0d34091,0x39034216a8034279,0x1b97570d341b9675,0x7035d3216503473d,0x5038212a68]
set_option maxHeartbeats 0 in
theorem stop_I7x14 : LevelN true stop_T 7 stop_D7x14 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 414 [0xe05a026cba6cba6c,0xf025a0190286d19,0xfde50921905a19b5,0x2e09a3e6ed6ae48e,0x8b015d13cd08a010,0x109172e80808c080,0x59141f5905909109,0xc6be059e62f0141f,0x41f40241f1954e06,0xf4a7b4a0441f5a03,0x7b4cd4a7b072ff62,0x9470f4a421f858e,0xd850d0ee4a50d097,0x2d92d930e1ee4a50,0x2f541f299592d959,0x299270e992990a17,0xbb87b8641faa8a5d,0xd8aa8aa809bb6bd8,0xb4ee850d3ee2ee5c,0x212199bb272f899b,0x905ee12591212121,0xf372f37e53a50900,0xd57bd03d741f3741,0xdfbd959c0f48d32c,0x3d69dfb6eea1e51,0xd951d7ee91dd9d2e,0x1a01a535841f03d0,0x3d90ec2e61dfb1a5,0x1d1af2e61d6cdfb0,0x9909901a61d8eec,0x3e99099099c2eb6d,0xcd099ee778d0ea0e,0x7202020202020207,0x8de4d114d5756ac,0xf7967c8d65675756,0xcd76e09eed009001,0xd941f1af7d8a2906,0xb909009009d9d03c,0x1f6b92b92b9232d2,0xb9aee232d232d2a4,0x41fe8e2b92b92b92,0xf3a1dc2d323965eb,0x2f672f572f8ed472,0xd030e50f4a0f3077,0xfe01f034303434a1,0x4715911d07059c41,0xd219475bee197059,0x8e4e0c3d2c3d82c3,0xee584e17ed658080,0x8d04e0790096565c,11]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x15 : List (List Nat) := decS stop_W 32 [0x342167538d034217,0xd1719042172d6190,0x401d2189870342f0,0x8503b0d4210c8703,0x26b17503b0d42091,0x75032ccb2177c903,0xa421b987034250d1,0xa77c903eb2175030,0x8d0382167c903213,0x215c6503826b1684,0x92167a9038216503,0x1719038421685082,0x34f0d17515e0342,0x967539034fb17539,0x39034cb175031fa9,0xd1bb750340911b75,0x34216ab985032c4,0xa2167c903212a75,0x27534209ec177c90,0x90821da65390d938,1]
set_option maxHeartbeats 0 in
theorem stop_I7x15 : LevelN true stop_T 7 stop_D7x15 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 480 [0x8e987d41f8781787,0x6d9d01d7b82daa87,0xaa872f93e157501d,0x5d182df4d15d01d8,0xf30de4d04d01d990,0x1f676767e41f5b0,0x7b27b26767e41f18,0xe209262097909262,0xe96e972f123a9de,0x94393434131f323c,0xed414141d5e43923,0x209209209209252f,0xb40cce4009209209,0x8449464194040405,0x4640946b449641f4,0x143434846b479409,0x15eee29129129129,0xfee179137e539d13,0x168a0f1b2e0fe5fd,0x68cd25792151fe15,0xf533fe2522fe3232,0xc90091956c0f1ba0,0x771d071d75ad23e0,0x6ee6c0196c19071d,0x927d09e05a0dde19,0xc44d81d199ee5a01,0x1d9c171e7ea72f7d,0xf150f81d42d4d0f8,0x1a9c4fe144d991e0,0xfe9c151f051ff41f,0x799701d9901d6fe5,0x538e3ed30d99801d,0x1f89cd0858582958,0xd2900d80351f8025,0x4b00d4bcad7fe00,0x8e7fe4b07fe98e4b,0x32d804b2c4b1be9,0x68d166e08080808,0x451f8ae0d8d451f,0xb41fed0f4f0f28fe,0x93202eb0f45d521f,0x551f3e1d32323231,0x193e1d323cab72f2,0x5959fe5910290290,0x9509590959095909,0x5953509590959095,0x915a21fafd653595,0x795959de6efd5955,0xd398b39fa39fa656,0x3d69d8befb493960,0x3fb5fb532d2ae2eb,0x2a02ab3d0aee6dfb,0xdfb7bd2a5fb2a5fb,0x6702d7d1eb3dfbb3,0x4e143e67afe6702d,423547]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x16 : List (List Nat) := decS stop_W 32 [0x4921750315d21997,0x342f0d11a850d93,0x996750421f953d75,0x5342091c3d770321,0x903217a903421ca7,0x75c9032f3d177c93,0x211d165036d34eb2,0x17504211d13a7504,0x821b9da753908292,0x1da6750294216750,0x854a07b428975042,0x46d750342f0d1bad,0x421f946d7503410c,0x675034290d189850,0x1d3409185034104d,0x539042180d75390b,0x21b4d7703216e0d7,0x75025e342175ac03,0x382168591d03821,0x9421770821da65c9,0x342091cad850d2d2,80]
set_option maxHeartbeats 0 in
theorem stop_I7x16 : LevelN true stop_T 7 stop_D7x16 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 447 [0x7d0d397397d0d767,0x293db48d36719639,0x79329303acdf4e03,0x404795dee3179323,0x2097273272624040,0x23a1adcfe2bfe096,0xa23a23a2ee15d23a,0x490e908b03a23a23,0x891989290290890,0xeedb1ea989a9029,0x75e651f29441ff6d,0x591a90751f87dbcd,0xeeaed59359ac59ac,0x59098bd8b9e5981b,0x6e594ce795979a2e,0x68598a8596597980,0x3520272097d20859,0x93953393535339,0xd0ff1d1303030303,0xf1f1dd40f1f1d13,0xfc72f17172aabe0e,0xc4ae11917118ed72,0x91ea1ea119118e19,0x5d81da4e1ea1ea1d,0x10cee72fe942ddcc,0x1f42d81d42d81d9c,0xd9c07e1c5d951f85,0xfc11fdfe9c42d81,0xa2dd9d5d1a450fa3,0xe1d5da2d1a991991,0x90404c940a2d0ad4,0x9409b51f009a51f7,0xf72f4394394c51f3,0xdd90d9404040d51f,0xe60f20d9e9d92923,0x23989e120b6d2020,0x1f0f592a082f592a,0x659161597915912a,0xd498e51ff9591959,0xd31ad8061ff51f49,0x49ade864ef9498e5,0x40f025b208498d9d,0x161f2ca190fd21f6,0xd00b07c050219263,0xf01992d611f1992,0x9019019070781ecc,0x19619709709261f1,0x4ee4db9d6ad01070,0xfe67afe67efe71a4,0x51f1716767000f1f,0xf1182f717361f178,0x2f561f5461f79282,56]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x17 : List (List Nat) := decS stop_W 32 [0x34217a9034218a7,0x754aa2d34217535e,0x41d4217545e03421,0x5ebd034f0d1754a0,0xa421754a055e4217,0x54a062d421754a00,0x21f9754a0342e1d7,0x50421f9fa750401d,0x3421770342189b98,0x17590321bb659aa0,0x4265e17590add342,0x1750421cab3d7503,0xe9492175075ee942,0x50d0d34920918503,0x7d167a903421f2d7,0x50bdd0a421750349,0xd13c8504e3d21fa7,0xd0315d2175034211,0x68503420915c8520,0x3414d2750d934091,0x9854a034921754a0,0x739034218]
set_option maxHeartbeats 0 in
theorem stop_I7x17 : LevelN true stop_T 7 stop_D7x17 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 312 [0xe6c8902908929089,0x45294294089ccd29,0x404040858080429,0x404661f9cd080808,0x9351de3293534040,0x2985845761f42942,0xad0c9009861f0858,0x111f30090100f03d,0xe680f100f0100f0,0x212153535339353c,0x19acea3ebc212143,0x5053cd0be01992d,0x19c95c950ad19019,0xca01913d196b482f,0x1985eca0a1d6190,0x9c9019f11f06b019,0x9294040404041900,0x909c949692969296,0x25e200f02b0c9093,0xd020a9d270f2022b,0xfa0d079dcd06aa9,0x2f5a895989400f30,0x5989591989598958,0x910202060d205989,0x3129179169961f16,0x9a61fd9535353539,0x1f0197009b61fd90,0xf0190190d61f19c6,0xe61f7500f071d682,0xd03decdccf61f71d,0x52953535329fcdac,0xae9a212303030353,0x47534e9d84aa2aa6,3]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x18 : List (List Nat) := decS stop_W 32 [0x4d75939034212a8,0x34285e175c90321,0xc4d17503091fc675,0x8390342169750342,0x427975034eb16d3d,0x54a032195e754a03,0x146d7507b401d217,0x421f903d7507b42,0x32d7503428904d75,0x34fb199680342091,0xa9977032fb199750,0x450d19968539031f,0x167503421a5e7503,0x903426b17530d342,0xa7d7a903421b3d7a,0xa903492165034921,0x42797a9034266d17,0x321bb42d650c6d3,0xd113d85042113d6,0x5082d42167503425,0x211cd7503490d167,5292756]
set_option maxHeartbeats 0 in
theorem stop_I7x18 : LevelN true stop_T 7 stop_D7x18 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 422 [0x957df9ec906916e0,0xdb303cbd69c985e0,0x4e9403030071f303,0x498c4905b040479,0x979419241940dda9,0x924194e1d424794e,0xa8e1d171f4241941,0xa8ad8da782f8098d,0x50d2be850d760f8d,0x9271f809f5e850d8,0xd882f8bb8bb80980,0x40404049cd0cc041,0x90600f02a31bd040,0x600f02a0f01f307,0xa439496e480f600f,0x94394394394371fe,0x3950939c93953943,0x8b0471f101f5395,0xccba82f982f1c404,0xcb6cb571f01d75d1,0x99b975d2de109709,0xb9363700f4999b90,0x3b93b93b93b93b93,0xfb932a31f3735b9,0xf39202c1d0202370,0x929b929595ef9671,0x2941d2969295295b,0x2941da988d0495ad,0xde2908929492941d,0xa929049a9d7d049d,0x5a49295a2949295c,0x295aa9800f771f29,0x9497fd02949295a,0x6a9019a9900f06a0,0x9b09b0331f190490,0x45e029029241f190,0x871f0190290191dd,0xba4901949a00f06c,0xb0490f0da90b00f0,0x3b03c3b03b0c50f3,0xc82f890c2d0b82f,0x5a0f63a551fd82f6,0xe2d3e2d3e2d3a2ad,0x971f8440f3a3e2d3,0x32901a0969390969,0xa9296929f9492969,0xa9941f499d0fa71f,0x69061fa949a92949,0x49b8db71f296929,0x2949a92949a9e8d,0x49049c71f049]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x19 : List (List Nat) := decS stop_W 32 [0x2169b97500a42167,0x3a7503421b5e7034,0x34213a7503401d89,0x4216c5e038216a90,0xd770382091748d03,0x934219c750342108,0x153d7d4d0342160d,0x5034156d67507b42,0x3199665aa3419967,0x16503414d2091870,0x503492167cdd0342,0x212a7503458d2097,0xa903421d5e7a9034,0x9188ba903420918,0xe942797e5ea90342,0x16a870341b967503,0x5d0342165034dad2,0xd3a750342fb3a77,0x68534ec166503425,0x8421da6850829421,80]
set_option maxHeartbeats 0 in
theorem stop_I7x19 : LevelN true stop_T 7 stop_D7x19 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 452 [0xe869e82f82986938,0x6e8292ce844e29a7,0xd50d40d50d80df94,0x50d09bb50da60f80,0xd40d80d40d80d7b,0x50d80dace40d2bd8,0x900905ce3be80d8,0x9049049030090090,0x9719071974904904,0xb7a7b19714914971,0x13ad7aa63d4cd4a7,0xd4a1097a097f61f6,0xad128a4a570f614b,0xe00fd00fc00f63d7,0x907051d7b255dffe,0x89ecd1e897a9070a,0x9089298908908929,0xf351f029029196c1,0x5740419029019d71,0xf00fa908c05b0404,0x99b999d0d99b9490,0x8b93de99b9990ab9,0x82dd95e899f988a2,0x990980983a874ef9,0x992ddb5d010f700f,0xaee23de899110ff9,0x6d82ddbadf92dd99,0x8f9f8d3ee8f4d996,0x694a913e694899f9,0x6939691969048943,0x4904904904906919,0x90490492b0490490,0x9009d909e71f4904,0x2089249009871fa,0x49e5947d029ee592,0x195919595a5925a2,0x5919595a595a59ba,0x1da94a89131d595a,0x80830b00ff0d8913,0x3bf71f080f71fbed,0xf79d870e23aa9e20,0x294a5d3bd805df82,0x194194092f142940,0xa19293dd8929081f,0x293dd893dd893ddb,0xf291eb29192f1989,0xb29281f19181f6f0,0x33934934934b319e,0xd30c94dd3494b49,0x93929392f292f396,0xd210f39293929392,0x3929392939293960,0xfcedc3d49210f29,0xd71742d142dbde21,0xc3ed1a9c310f9942,0xa2d9c717a2d1a2d9,0x38e94e000f99]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x20 : List (List Nat) := decS stop_W 32 [0x1f93c81903421b97,0x503421f90c850342,0x6e0d7504f5e21f97,0x3e9d199675038c1,0x183d7a9034091675,0x503406e217034209,0xd1ddd703e94219c7,0x34250d12a8504250,0x85034250d1d3d850,0xdd13c7703e9421b9,0x7503426a3a75032e,0x38c8167190382091,0x27975034234d1750,0x9c9034216850d934,0x85d175aa0321bb75,0x5321d41996750342,0x1c0d750340973d17,0xa903420918503409,0x67016e34219c771d,0x4eb11a6850421ddd,0xa68703eb211a7503,0x503413a1]
set_option maxHeartbeats 0 in
theorem stop_I7x20 : LevelN true stop_T 7 stop_D7x20 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 382 [0x7b157193d16140d1,0x193d193d05d140d1,0x481f09ea09381fea,0x2939c939e9392939,0xa909395395395395,0xa90d0d0a98c0a90,0xdd1dd4900ba90a9,0x59492f4980bcd5dd,0x410f359ba59659ba,0xba510f59ba581f59,0xa59751feb59ba596,0xd6d681f02592ea2e,0x1a010d0808190198,0xc9e9c901b4040e90,0x12121217980e1a69,0xf300907906309bd2,0x232328b303009781,0x81f7b7eecb7b2fe3,0x618c0f7aa64d4cd8,0x6c1ecdd15757701f,0xec3e792f692f592f,0xed9ebbe64d2ae1d6,0x1d7ce6cefce43ecb,0x990990a81f981f5,0x29990990990f9b6d,0x9129161491291291,0x1291291611912912,0x294e94e9e6d4b81f,0xf7d0170142940404,0xd81981981a2cee4d,0xca411fb98193802a,0x9642941942919868,0x4cc4794e9cc4cc42,0xb929c81f19419429,0xaee9929990ab999,0xe9080198019808b,0x9a00fa90e9200f49,0x981981c89131da94,0x198e0d859898fa81,0x90f90d81f0f90f98,0xf15150cdf9d81f0f,0x5150cd1515151e81,0xcedc99ae14fde81f,461]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x21 : List (List Nat) := decS stop_W 32 [0x914b8703213a1a7,0x6951902921550382,0x9185aa0382170382,0x294209175032c420,0x1675082942091850,0xd61903211a670382,0x503268d167032161,0x126e754a042f9897,0x74a034219c750342,0x10c1a8503a0d2189,0x750342136e750342,0x492189750342146e,0x21759038c4167503,0x3420918590321d4,0xa850342181d759c9,0x9178d8503492091c,0x342183d65034920,0x1d80d77390340917,0x5342b21fa750421d,0xec13a670342144d6,1332]
set_option maxHeartbeats 0 in
theorem stop_I7x21 : LevelN true stop_T 7 stop_D7x21 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 453 [0xded00e3532379353,0x51d080f11cd19d35,0xfd2d7ce0dbe61976,0x3e0f250f7f81f8d0,0x91ffae6fe4aecbe,0x2f391f291f7191f6,0xf6130f4ed992f89,0xd4cd097097678a73,0xafe7610f2bd5cd8a,0x930309a709709676,0x909a05bc9df1e061,0x99a099a090ad1901,0xdd1d178910991961,0xdcd1db2dd9a92f3a,0x91fa3d9cc5ddca3d,0x11edb92fe9a3d194,0xf7e112d19591f12d,0xfe00f12da3ddcc5d,0x71a3d350f930fb11,0xd2edd9c00f12d171,0x56181587b63daa12,0xcd8aaf9aa41415f9,0x163db5d99a999a95,0xdfe710f310f9979d,0x76761daa865d000f,0x976704d1f3d7676,0x765d155d7097efe7,0x92f4bc92f13d4b09,0x4be92f691f8ca8d,0x52040c90691fca8,0x1f08908908905202,0x1f4891f6a4810f79,0x9439439439991f38,0x7947905be4904943,0x4050795404040e90,0xa3910f3932b39340,0x39c91fb91f3a91f6,0xc990503393393393,0x908a019031d09900,0x2f193d719009c901,0x947924d91ce14df9,0x4b1d419424e97941,0x370f424194192419,0xfd91f0096dd6ab1d,0xf9917a997aa0da10,0xa65913590a2f6321,0x6359410f3eb410fb,0x6510f5f0f591eb59,0xd7ad28aeeb59e91f,0x9d28d8a9e21e2835,0x6121212121214ad2,0x3393793938b39321,0xc19019ec19339339,0x902901902902919e,0x4904904904904]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x22 : List (List Nat) := decS stop_W 32 [0x34217539038212a8,0x750342156e71900b,0x8903d8503401d13c,0xa2d3421897503421,0x18975041d4218975,0x70342128d6500a42,0x42166e7503421acd,0xca8503213cfc7503,0x3421ca685034213c,0x918503492181d750,0x20911a85032c4920,0x34209178d850349,0x2165034209fdd185,0x302d42b218030ed4,0x21850315d21db750,0x9038216753903829,0x161d819032161d61,0x342161d685034209,0x1abb967702921550,0x17720d4a03217503,0x34211c750341ed2,89]
set_option maxHeartbeats 0 in
theorem stop_I7x22 : LevelN true stop_T 7 stop_D7x22 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 453 [0x6fd70700924e0f3e,0xd6e1e0970937d7cd,0x83e6f5db0d4747f5,0xa2f3a2f2a2f1a2f1,0x5d6f5d60a0f5a2f4,0x7dd67097096f5d6f,0xc51f0404040407dd,0xd940f91f40791f4,0x95395d9290a1f0d9,0x5395395395153953,0x5091395c6d539539,0x5379532913539539,0x6a2f1932e3535353,0x1d6dee0d1929b929,0xb9291989296de892,0x1d29311f1929b929,0x694694c969429042,0x4694796940694694,0xf4009079040db439,0xd9092a1fd90091a1,0x23293929393a1f09,0x3b1d3193237a2f6a,0xb1df60f323232319,0x21f991500f49949,0xa962e9a2f8a2fd1d,0x95bd9917a997a17a,0x4731f699ad310917,0xd659b95948943069,0xb10f3b10faa2f6e0,0x959b9596359b10f3,0x92b21d59681f659b,0xb4d4a1f31990d399,0x19b4dc10f3d9ba2f,0x70195a1f0190190,0xe2e2a32d190190ab,0xf109da0f1c40ff1d,0x93ae1972ab3dca2,0x1f7b64daa19092a1,0xdd157576c90f17b3,0xfaa8ee01daada2ff,0xe91e9956e5cd6a1,0xede5fe99dae164da,0xd8ceb8e0deb4e6fe,0x2d7678a1f7a1f61,0x17670de1fce76767,0xc1293955d4171dc7,0xf09d2defed2d65d9,0xfe08ee00f9a1f361,0xdb30fd11f096fbed,0x69e2096ea2f09d2,0x52abd42402020202,0x29529547761f2572,0x2a560b652a5392a5,0x1906dfa2f188e06d,0x6d1906d1969c969,26242329]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x23 : List (List Nat) := decS stop_W 32 [0xfa75032ed431d218,0x4cb21ca853431d21,0x342177030a216503,0x850342186e7776e0,0xd821750342f9893a,0xd934cb209850345,0x8a85034209196e85,0x29a18a8503492091,0x74a03421a6e75034,0x8999750341dbdc1d,0x7503421b6e770321,0xb2d2165903421c6e,0x217730d034217703,0x3cb21fc77a2d034,0x1d7503420911d185,0xb342175034279c,0x3421770d6e342177,0x75034cb23a770e6e,0x2921b97503427989,0xda750363d8217508,0x842091da85042091,80]
set_option maxHeartbeats 0 in
theorem stop_I7x23 : LevelN true stop_T 7 stop_D7x23 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 412 [0x1515d95aa1f39539,0xd009bbd040451515,0xe6979ba1f6909f6,0x9bb6bbeee36e4ce4,0x979697969bb69796,0x6b86bb6bb7969796,0x8098098686268638,0x9e97949793496879,0x190c989d61949194,0x97019c60f07711f0,0xd489043ccecd1900,0x6a36a048943c902c,0xde39b49139b798dd,0xca1f34661f040405,0x934be233a377e536,0x9d9ce32323fde537,0x40b05079505066de,0x190190c906919050,0x9d10f79697969190,0x250979501f09cfeb,0x5250925209262525,0x4682e48585863ce8,0xa99d40404040408a,0xa1f09d909da1fd98,0xb0d640404049cd0e,0x496b0d6b0d4b0d6b,0xb2f1b2f493a0b2f1,0xd6b0d6b0d6b0d12,0xd6b0d679097909b,0x4a64a636b36b4a6b,0xa64a64a64ab98b98,0x64a64a6790979094,0x26280d280d6326b2,0xd27920980d26280d,0xbd3b33930308b080,0x39339339dad89d31,0x1dc1093b2f122d13,0xa4fe122d122d5d0f,0x7a0190fae1531f1e,0x57a019019019050,0x43d1ad5dd9619019,0xb1f53d143d19fa1f,0x43dd5d73e153d190,0x53d171743d143ddc,2682878]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x24 : List (List Nat) := decS stop_W 32 [0x218a67d870329216,0x754a0395d2175034,0x91f985034297d89,0x5034287d89750342,0x919975903431d217,0x3c2d41996870320,0x2168503e94199685,0x34f6e217503414d,0x94c75034cb212a85,0x421b980d7503427,0x42165034eb12a685,0xd034213a700d03,0x3420918720d03216,0x774a03211a7a90d9,0x89996850342f3d89,0x3b2d41996850341,0xb26b180321699965,0x850349cb2175034c,0xe1d168503423ed16,0x7503488d21750342,0x381b9675038219dd,80]
set_option maxHeartbeats 0 in
theorem stop_I7x24 : LevelN true stop_T 7 stop_D7x24 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 350 [0x97091b1f7797797,0xfebe710fc8ed00f,0x3030290097097ff,0xb91fd941dd9408b3,0x3954d92b1f09d909,0x506904394394c94,0xf2628a2e10f69569,0xe74d27323a87ed10,0xa28a2620972c1d0e,0x29029f8d9a74e393,0x40404040a923e290,0x47d0278d8fe04040,0x5b2f44b2f3b14f0d,0x8ed452d439296b2f,0xf14141414143b43c,0x1212ea212152dd30,0x196c1903b1f392ea,0x19f10fde0f029029,0xc730303030190290,0x2756b81f2572ac6a,0x1e6c89674b1f6567,0xb561f890899bfcda,0x371dee3735373736,0x93900d3980801937,0xd8a110f66d020ff,0xd0f631f6097098a7,0x9ce70d8aa41f6bdc,0xee2be50d0ee09709,0x8d04047097093ee2,0xcce30f0dd7d0495,0x363193030305b363,0x90a9ee0f29029029,0x90804e2902902902,0x9465b1f14e9e4102,0x4640b42948b4794e,0x9e0505010506b1f1,0x4fe06cd80f6e0995,0xc3df6edaeaaea4e]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x25 : List (List Nat) := decS stop_W 32 [0x407e217190329216,0x750395d2f0d17503,0x1f9685032f0d14ed,0x750342117e750342,0x421c3d750342127e,0x417703215cd65903,0xd34209175390321d,0x4175034929a17530,0xd034209175390349,0x91750337e20917d6,0x3e94091747e03420,0xd18500a420917539,0x8ad19c75034209e1,0x750342113d680342,0x4277d1750342198d,0x7503a0d213c750e9,0x9382b975034215ed,0x2a85036ed821750d,0x20d03216503821b9,0x8d65c90382091819,0x331d21ab7503410,5]
set_option maxHeartbeats 0 in
theorem stop_I7x25 : LevelN true stop_T 7 stop_D7x25 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 436 [0xfa0f709d2d77b1f7,0xfeaeede3aed9e575,0x20dab1f79b1f68b1,0xf6030f757575757,0xa05b490560b05063,0x906a9019a90a51f6,0x1fa9009704964904,0x9391ae9391a009bb,0xe9079406407901a2,0x5079540406400b40,0x79500906b1905040,0x9149149696401f69,0x2e049cde85b08066,0x9129129492969a94,0x1191291291291614,0x2812121267d12916,0x28d1283d21e12121,0xa490649f00f0227e,0xa90baa90cb1feb0b,0xd905b49064904906,0x94904906a9019a90,0x9019a90d90794901,0xb1f25e27e04907ca,0x80db1f4ad0839ed,0x192591ce34e26932,0x5921959269792792,0xe3ec947a50e59269,0x91989489430c9459,0x9598959895989598,0xe91a598910d7b2f8,0x479b941a291ae91a,0x94194b940794e979,0xc9860f19541fb941,0x5b3810f079397959,0xfb1fa61f0eb1f6a0,0x9793632930630193,0x8cd3293630b3293e,0x5dfb841ffbea53fb,0xae24dea03e6cdfb8,0x7490f0190ea85dc,0x970190190190ab,0x7eac014ed9619019,0xfb8e16ce5756ac6b,0x72b0f65675756af0,0x4e14d03124d7aad6,0x9739293929397d93,0x90090092939293]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x26 : List (List Nat) := decS stop_W 32 [0x421897503427ed17,0x703421899c7507ad,0x99c0d7590363d421,0x3426b50d1850341,0x13c7503a0d209175,0x1750349166503492,0x4266d175038ed209,0xa90d0d3421750d0d,0x1d3d773903e94218,0x1d341b968500cd42,0xa5d7703217cd650b,0x500a4216a7503421,0xa215500a429a17,0x209175ac34213c77,0x5ac3421c1d75ac34,0x81db750340c893a7,0x8539038091753903,0x4209185034982091,0x53431d2189750329,0x34216750342fb168,0x5aa0321fa75aa]
set_option maxHeartbeats 0 in
theorem stop_I7x26 : LevelN true stop_T 7 stop_D7x26 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 435 [0x1191414141411914,0x5079540340f12916,0x1f10d8939894040,0x98939301fec0f89a,0x190190190501903,0x929096b1901905c9,0x929092909295290,0xc9e90c9061e09295,0x6a05b490649120f0,0x4906a9019a902a1f,0xf00c1f6a073910f0,0x306301931c1fda1,0x34d0a08c2b049049,0x7d0a8ddacd092e49,0x490a00a490a498ce,0x908c02908c01e0a0,0xa90696a05b490194,0xd90d9049069a9019,0xe395aa95a4902c1f,0x95a39a939eb5dd65,0xbed695a195aa95a2,0x20ff98bd214ad18d,0x49a90d6dbbf9692,0xf6989e0490a9c71f,0x9696697969cee3c1,0x1d492911d2966965,0x2911da929e979291,0x535329134c1fa949,0xafd3563535319353,0x1912121216121212,0x3fe1fe69efd12161,0xb21f09c8d632e1de,0x6e06e50e5c1f961f,0x609798b2f0965ee4,0x3fa36c1ffa3fa309,0x130307c0294929fa,0x8be100d101cad00d,0x91ae1710100d100d,0x59e068d1069d8019,0xaedbe33eabe009e1,0xf1099497cd0fe0f2,0xa1f491f09915b500,0x4951d4bd9b2ffadf,0x9e949ab2fe9796dc,0xf029d00fd9619e9d,0x51539539539a9280,0x7d29029029539539,0xd0d29b929bfe4b0b,0xdb9a93cdb9c9d29,0x291ada9b929b929d,0x808c1d808]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x27 : List (List Nat) := decS stop_W 32 [0x217c75321d420917,0x516d342167530d04,0x911a85034091ca68,0x3420916a8a903420,0x41b9d770321bb650,0x5342ec893a773903,0x3413a75034893a67,0x8a90384209187390,0x18ab98503418a996,0x75042091f9770342,0x89b92a8a90342189,0x9034942091853421,0x11a68525d3421675,0x342091ca8503409,0x6a85034285d168a9,0x902180d6503429a1,0x2d17539034ec177c,0x3420918a8503421,0x1fc65034257e17a9,0x75067e42167a9032,0x50dc1d7503410c3c,328514]
set_option maxHeartbeats 0 in
theorem stop_I7x27 : LevelN true stop_T 7 stop_D7x27 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 334 [0x80e980490190490,0x6dde949049049049,0xd8aeb0aeb1eb1bcd,0x959aad745904705b,0x69a171f620e41971,0x7c1f2b932632d609,0xa2271f6327c1f39a,0x70f69a2220f62b99,0x981818181bb2f17,0xda2020cb2f023231,0x9d2da2da2da125d2,0x1f1089100a2be0f1,0xf591f581f4bd8ae6,0x9709bad7a9b2d0b1,0xd9009db2f0120930,0x1f8c1f0090c91f30,0x5c39898c1f48e09c,0xac1f5a89320f3989,0x3989399c1f2b1f89,0xea29d98939893989,0xffad2a0f1cb1cb0a,0x1a49291a1cb2d571,0x49a929491aa91a29,0x10fbcd5a73d0a129,0x902909651f0420fa,0x51f0290a953e2902,0x98fd61976121212e,0x35975973596cee67,0x796ffd59c21fbfd6,0xd239260d2fa3926,0xfa9729a929729726,0x899bccd5a895a831,0xfba141414141416b,0xf99d890890890d80,0x90dd55e029029341,0x89a989a902908902,0x1aa9291a49291a29,0x10f3060d49a92949,0x7c30520f3060d08,3]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x28 : List (List Nat) := decS stop_W 32 [0x277e171939034217,0x750340918a685034,0x395d21674a032199,0xf96750421f999750,0x75034219ed750421,0x321bb7539340912a,0x75042113d67570d0,0x13adb75390357d41,0x750e4d4213c77032,0x240d165034289c1d,0x50d9349209181903,0x4210c7507b4213c7,0xa7507b420917507b,0x34cb21770321992,0x6a850e4d420917a9,0xf9893a7503421a5d,0x16538d0382175042,0x382921b9850387e2,0x9216f1d082921650,0xa850342197e77082,0x739034218]
set_option maxHeartbeats 0 in
theorem stop_I7x28 : LevelN true stop_T 7 stop_D7x28 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 422 [0x35d95d1da07d1da1,0x1515161bc1f1bc1f,0x29516eb2f1aa1717,0x3ccd8ddcc29529a9,0x7253232326f9d252,0x1f251f0290296db3,0x9931f353602906cc,0xfde3020f57e53533,0xdc1f0300901a009,0xddc1f020f01a471f,0x93e979363293936e,0xf33932930b363392,0x7cd298fe80298ca1,0xe82935e82957d808,0x98ca8ca2ca8ca49,0x2f0ec1f0300901a0,0xfec1f671f0c2ffb,0xa8e1fc1f1fc1f10c,0xd3d4dd3531491391,0x3dd3d3d3d0d1f535,0xf0d3d3d3d3d3d353,0xe9d9079eb1f3620,0x5208b301c2f1d1f3,0xe52c2f3d1f562d1f,0xf6e20f751656e1c3,0x3079acd2cddb3430,0x1f439720f39b461f,0xf4394d51fd947989,0xa030404394f0d4d1,0xe5d1f01a305d1f01,0xa91f7a0c9720f0e5,0x927a0f0d0ac1f890,0x925092092520920,0x8906be8908920925,0x9890890890ba8919,0x90d9620f0897c891,0xd1fa90d90790c1f4,0x890202890490f0d6,0xc9dad07d1f599f0f,0xf1515151d8e15130,0x8d1fab71579153d1,0x9ea093c2f18d1f7,0xa85d122d03eea24d,0x97151f1a11f7eaee,0x767610f6719702d1,0x2d6767310f1c00f,0x9125a9050a905067,0x97093090bd370970,48]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x29 : List (List Nat) := decS stop_W 32 [0xd21898503a7e4217,0x770321e0d650341e,0x40916850420911d1,0x3450d3a6750d0d3,0x321996190d938265,0x50d7703240d16190,0x34f0d16754a0342,0x1997503429a18985,0x3421b92a85939034,0xfb165034fb167590,0x503b2d4209187032,0x34213c75034cb167,0x49217a9034166a90,0x3b7e42091850d0d3,0xd17cdd0342091750,0x3c7e421750340976,0xa18503e9429a1850,0xeb16e0d85030a429,0x2175342ec1675034,0x19082921655b0829,0x19082172d6]
set_option maxHeartbeats 0 in
theorem stop_I7x29 : LevelN true stop_T 7 stop_D7x29 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 463 [0x3952a29303030303,0x69d1f09691dc81f6,0xf93e5d313e5d632d,0x9496bd63e5d3e5d3,0xf98f9d4d1491491f,0x91c1f49009d906,0xcd41d49009ad1fa9,0xae7ee9be54905ddd,0xcd1f3bd1fcae8ee0,0xf54c2fb7e57b1f5,0xc20f820f5820f582,0xad6567670d230f3,0xd95d174d575670d7,0x1f767675756f4d15,0x72d6149149772dd4,0xb0808c9072d672d7,0x739d71f80cc1f808,0xb397e0f7a3921239,0xd100d10100d22e39,0xcd910c95d1510100,0xc17d2c0c290c4b02,0x1f2c02cdd1f02c00,0x4dd70d670d010fdd,0xff9d4980f5474574,0xf57509409c30f7b0,0x10fbfe1be5c2fe10,0x9646467475754640,0xd0d10f61929f929f,0xdc4d6c2f034d99ec,0xba8901989320f098,0xad1fea1f06d1f5a0,0x2900a02908906b89,0x7d0a00a0295c0290,0xd0accdfcd086d492,0xa490a4954ea9c4,0x90510f84d0a0290a,0x496a290aa90aa902,0xf66a49dcde8e396a,0xa296a396a400f121,0x90939790919400f6,0xa094901949009193,0x49009a9019a90095,0xdea90797fd490790,0x9a09aed1f09a0498,0x395910ed1f09a08b,0x9e591f0d281f7959,0x619121212126dcec,0xda71f1a7c2fdfd21,0x9fa29fa29ade39d0,0x9fa29fa29fa29fa2,0xf811f7fd1f749fa2,0xd9dd7e7e18c2ff41,0xf67add7291fadd9d,0xd675fe1bbe767610,0x1f676702d767674e,0x7678a1f1a81f670e,6]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x30 : List (List Nat) := decS stop_W 32 [0xf0d89750d934cb27,0x754a03426a750342,0x341b96750340910c,0x91750aed34217590,0x21caa7d7a9034920,0xc75030a420918504,0x3429a1750321bb7,0x4d75bed03421775d,0x3421d7e753421fa7,0x1ab7503821d21750,0x20918afc85390309,0x8a8034218a9c7503,0x4cb28975034273d1,0x21770321891a7503,0x3e7e421759a8d034,0x2a750342ced79750,0x6703216a65034279,0x7034211c770329a1,0x321db670342174d7,0x6965032153d4b770,1639298]
set_option maxHeartbeats 0 in
theorem stop_I7x30 : LevelN true stop_T 7 stop_D7x30 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 503 [0x94e948d4ecd66e29,0x9abd42974294204e,0xfa90910f4908b042,0x800a00a79e049320,0x959c2f0c3d17e05d,0x29b9391e1f09539b,0xf0ba491dd009b9,0xfac2f4906a9a10f3,0x9e97ae97a64902c1,0x1f0ca06807a40e61,0xa0971f2e1f8ca02e,0x191a91491291290c,0x12917c1291291291,0x391b5b39692d667d,0xb6c91be9090f61b6,0x6233933933960b61,0x232320b326323232,0x9bc01905b0bc190,0x69e081c0f0808190,0x9890097038019e8,0xec8902908929089,0xfd94d9439449049,0x1375373439439472,0xbce37373573735be,0x19fc19178ec31ffc,0xfc19fc19c969c969,0x303b040404040419,0xf8908903c890bc2f,0xe30f8903e1f30cc2,0xf808290840803e1f,0x46ac83bc41f80060,0x54c1f7d1f081f8cd,0xfeac4c44c474ac57,0x20e575721f4cabd2,0x75754649fe26ebee,0xd596b1f159464574,0xcfd5de7acfd5918c,0x21f4a08d14a22e59,0x5909159109596598,0x2f67d14a594a598a,0xdb9e591591594adc,0x94a14a7a59dce149,0x86809286b0985915,0x8686864868680979,0x16d630fe16d3aaa3,0xa16daa8a38a35795,0x6d3b2e0fe9ae16d3,0x1f565670d63ec2f1,0x533d570d5aa0f64e,0x33d51b5d4925d149,0x60707d61f07633d5,0x2d1f68a78a68a607,0x1f6a1f1881f09709,0x1f6f81f096e1f65e,0x7e1f6096709709e2,0x330fd20f0e1f67]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x31 : List (List Nat) := decS stop_W 32 [0x321ab75390381997,0x5a2d0321ab7530d0,0x421897a90d934217,0x3401d21f9800d03,0x42175930d0342175,0xf7e3421759a2d03,0xe2175900b3421759,0xa2d3421fa7503408,0x21ca750342118e75,0x3421ca56d850349,0xded7a9032091fc75,0x41d421fa75034279,0xd7504250d113d750,0x42893a75ac0421b8,0x17530d0382175ac3,0x5b0382175a2d0382,0x213b750321fa4b75,0xc7507ad421650294,0xed03421719034211,0x4217a94a0342175e,0x3421892a8d4d4a03,1337]
set_option maxHeartbeats 0 in
theorem stop_I7x31 : LevelN true stop_T 7 stop_D7x31 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 364 [0x9a100d101cad00d1,0x219995d1510100d1,0x8080800920920925,0x8929896c6ee8980,0x9892989089fcd86e,0x4d1f5a4520ff91f3,0x94394398e1f481f4,0x939090a1f3943943,0x39c939011f0989dc,0xa88d42e095580f09,0xb6b52a52a52a502,0x6b019069506906b,0x19009c901908a019,0x9fc2f0a1d0190190,0x19009c901901901,0x8080802095252019,0x4904903080808080,0x31fbbda0d0290493,0x8ed91f49a0d10e02,0x790a0d221f496ddf,0xd04919490cb1fa0d,0x408aa90420feb0d,0x43bd50f40293b429,0x2a40401a80808080,0x22a940f22a22ae92,0x9e1f29e1f161f279,0xadcdec6d5030ef0f,0x1909505050790795,0xffd1f70910150509,0xd3efa0d2ff31f7f0,0xadd75757ab1fadd7,0xed1780808081d2f8,0x17093d2f0ce2d2f1,0xf9a1f09951f6e0f7,0x3e54519519395830,0xdd6575626d4d2f19,0x6d140f626d8426d7,0x48b42947dd626d62,0xb47c429794e9f9d,0x8908908908908904,0x2a292a292a890]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x32 : List (List Nat) := decS stop_W 32 [0x106d759390340917,0x3421a6d75939034,0xc3d6770326b19975,0x32091cafc853421,0x691a650342128e75,0x9770342138e70321,0x26d214b7703213a9,0x1bc7190321db6503,0x5038409168190382,0x9218a75032942168,0x754a3431d2175034,0x1f93c7504211d189,0x503421f946d85042,0x34289750421f90c7,0x18507b421675036d,0x94217a90d0d34209,0x503421792a8a903e,0x1d1d7503e9421bb8,0x32b21fed77c9032,0x3d175c90342b2185,0x34eb1c0d75034eb7,80]
set_option maxHeartbeats 0 in
theorem stop_I7x32 : LevelN true stop_T 7 stop_D7x32 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 416 [0xd8d179e015e1080,0x5d2ffc157d2de35d,0x1fc131d1fc1fc101,0xb4e94746478b41fc,0xd43c492d40b46471,0x525bd0f34341b492,0x925209252509252,0x979a0d4904904902,0x4045b40409420f3,0xbb69bb69bb404194,0xef5e1eebce69bb69,0x680920986b33be4e,0x2862868686809798,0x579232524dd32526,0x75a1f0707323232,0x90f567670d190707,0x57569be70d261f69,0x756a0e91e1ae1d6e,0x15717161920f1675,0xd1f1920f7d2f6d2f,0x9b1f166e1f1920fc,0xd0a8530f031f191f,0xe982dd5dc5db0e63,0x981d49e91ae94939,0x80f391b710f1a493,0xedb3029032903a93,0x454795415038dd05,0x8d2f439439439439,0x1f4009991f40371f,0x90e9d939d940098e,0xae1f08903030890c,0xc94399d2fd0e8903,0x90be1f0f90394394,0xb300f5ddf9be1f0f,0xf05c0f0db00f39e,0x91f38d2021939ea0,0x804040805aa95c0e,0x8f9e06fdcbd8037d,0x8198d6d96d819839,0x59159196d220f839,0x21f9fd191d591591,0xdce1f19deece599,0x939ce1f3990d6399,0x6d1de1fad2f39097,0x9ee1ffee31d0d5ba,0x953953953393393d,6017779]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x33 : List (List Nat) := decS stop_W 32 [0xd4213a75052d4216,0x6503414d23a75052,0xa0d213a7503a0d21,0x13a770342ec17503,0x50342148e7503492,0x158e7503473d13a7,0x503413ac0d750342,0x8215a7503831d217,0xd17190382cc17503,0x342168e7503425a,0x2189750342178e75,0x21f98903d850488e,0xe1750398e4217504,0x3e92199750342a8,0x8ed216503458d267,0x917703421c3d7503,0xd421b3d7525d3420,0x2a7a9034216750c2,0x342791a75034921,0xb8e175034279fa75,328514]
set_option maxHeartbeats 0 in
theorem stop_I7x33 : LevelN true stop_T 7 stop_D7x33 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 366 [0x954e1f1951491495,0xd1f329353293531,0x9535329532953535,0xce0f392939296db2,0x303063929396120f,0x2526240d240d3030,0x2fdedbde2328a279,0x30303030303030cd,0x30303030303cc030,0x9105050290505030,0xf700919057070150,0xfbd1f1fe1f070790,0xd17156175e1f1fe1,0xf091f8b1f16fddcd,0x104904910f20ff21,0xa905a9050a905010,0x39439454c9539450,0xf861fd939c939c94,0x4040404046404ae1,0xcc4194041940640b,0x5b95406419404040,0x4d97e57956521e1f,0x7961e523a5b9509d,0x5790957909f8d18d,0x1969096939096909,0x5262526919693969,0x1f4929d909252509,0x29d9771fa929d90f,0x6929694929692949,0x9049049029694929,0x495c04904904904,0xd1f1f20203249049,0xa35e21f1ff0e0278,0x9ed33c3398381326,0x9295295818181818,21146]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x34 : List (List Nat) := decS stop_W 32 [0x21c8d750342c8e17,0x7503421c8d7500a4,0x4e8e217503421d8e,0x21750342f8e17503,0x342b21765d0342b,0xfd217500a4eb2177,0x504211d13c750340,0x3421675342ec13c7,0x3a6750e2d42165ac,0xe2d4213a75ac341,0x13a75342ec1c1d75,0x50342109e7500a42,0xe1d3a750342119e7,0x85390821da750342,0x29215a75038214b6,0x3b719060d8216508,0x75062d4216503421,0x42103d75034229e1,0x2170342132d67503,0x209fb18d7d0363d4,20532]
set_option maxHeartbeats 0 in
theorem stop_I7x34 : LevelN true stop_T 7 stop_D7x34 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 381 [0x9691029102902910,0x9692969296929092,0x969492969295c1f0,0x9ba1f69496929692,0xe9790cc49064902,0xe94044906a900ba9,0x48b6946940404794,0x3919171e396c3940,0x40f5a39de1fdd2f,0x3aed2fc10f1ebd39,0xa1f90dfbdfbd3a7b,0xf093a09790990d64,0xfd90d09fd2f61c10,0x153531ebd5fdfee4,0xb3ee1f0e2f535a7e,0xb1f23d523d51fe31,0x9560b623d7923d53,0x1f3009fb1f30d903,0xdfa360dfa30092f,0x904904908b03fa36,0x9060d04900929504,0xf020202020204904,0xe3232323235236c1,0x353532fa2fa2523f,0x3295353295329329,0x2f12a12a29532935,0xe12ae40f12a12a1e,0x71191611a161733,0xaae061d180fc4e01,0x79dd2e2f1d7e78ce,0x11f2e0f7d0f73f1f,0x391f3f1f9dd051f9,0x1f1981f5657e1f65,0x729765656502d57a,0xfa97297297a929e9,0x954b1f19295291b1,0x5295295295a92951,0x30d295295295a929,0xd169769cb1cb75d,0x17e175d9930daa3,0xb0190ba01972e05c,0x429c7d7c190560fe,0xf4194192c02911d,225]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x35 : List (List Nat) := decS stop_W 32 [0x34216703b2d21997,0x165aa3420917d6d0,0x34926b175082d42,0xb3d7516d34209175,0x349ead2175034921,0x7d750349266d1750,0x320911a7a903421a,0x1fd17703211a6770,0x750342139e750342,0xd8d21750e94290d1,0x34d8d290d185034,0x9e21750342fd1675,0x750342159e750344,0x34213c750341db6,0x4217503413c6700d,0x507b42893a77ac03,0x3fd816503821c3d7,0x9850321abc3d7503,0x2f0d1754a0342f98,0x503410c997d4d034,0x5038c216a7]
set_option maxHeartbeats 0 in
theorem stop_I7x35 : LevelN true stop_T 7 stop_D7x35 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 439 [0x10fb956b96b96565,0xa60795653f0f2561,0x2902960b603030b,0x1e602906f00fdb0f,0xb92919b9a90beb9f,0x1496919692987ea9,0x329699d1f1969149,0x49a952e04958d290,0x4902949292ba9290,0x800fa908b0c9900f,0xf1f296a49296a490,0x9296a296aa9900f0,0xb24f1f3e2f232294,0x962626194f1f262d,0xbe71f02170f62621,0x90a0d07949200f0d,0x8de0490a0da9019a,0xf05a0ba4901949,0x9ad55d7a49009a98,0x93697a597a497a69,0x7ac1d73d1eef3d36,0x8a4a670f615bd4a1,0xf969f984a73d29d1,0x8a1f991d73d69369,0xcd8f94965df98a1,0x3bd173d4ee04d1cd,0x2916912969169899,0x929694929693c1f1,0x9092969296949296,0x4c0f694290929692,0x94048b694694b71f,0x9693b0f49d906942,0xf9939dbd39dbd39d,0x31f5e2fe31f394e2,0x953393793e93393d,0x95390b3963958b53,0xc99149995993953,0x490c4999540f3999,0xf30193520f0b5d99,0x1fb61f01d1f5a781,0xf49060d0307c32f,0x90f10f31d060d012,0x900e2da3a2da2da4,0x27920920936d2620,0x3c931bd026209279,0xb7ab505091905030,0x1f15f1f7abc61f7a,0x490c92020092025f,0xb51f5abb1f49019,0x3293293794907ca9,0xf03db304be329329,50737265]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x36 : List (List Nat) := decS stop_W 27 [0x1e0d8503b2d42168,0x3431d218503e942,0x917703431d2175c9,0xd421e0d800d03420,0x8503477d167503c2,0x321b975034216a6,0x23c750302d2167c9,0x34213a44d75034cb,0xfd75034f0d1c1d70,0xf1d0382165038214,0x3842797fcd038216,0x8a997b7d03421650,0x750342798a770321,0x49091675321d4216,0xc7503427969e7503,0x349a167034212a9,0x216850382d421685,5255332]
set_option maxHeartbeats 0 in
theorem stop_I7x36 : LevelN true stop_T 7 stop_D7x36 := levelStep_fast (nl := 1017) (nx := stop_X6) (decH stop_P7 279 [0xfe29e979b9293929,0x94de109d4de99ac,0xde096aa1f093a5d9,0x4901949f10f00fd4,0x19a903a1f5a1a1f,0x64ee91a794907ca9,0x491a1ba91aa91aa9,0x905905901b49a91b,0x9159126e06ad5905,0xce9fe191d5915915,0x62b15eeeee9bd595,0x70f6a396b3e2b6db,0x230620fd90d906a,0x5190307c02020202,0x7190590f19019070,0x7197197041f18f0f,0x1414794794197190,0xf0f4e3d60e141414,0x1b404f90f3b5e0f2,0x319719297e3d07d4,0x73737347e7309309,0x947093bad0bd7373,0x9047940290429047,0xddcd4908c4904904,0x42904491dd8c06d,0x8089cbd8043b4029,0x29810d80e1e80829,0x49b9d5b1f2949296,0x81fa9298c49a9f7d,0xf91bf949da949291,0xe9f91bf939f51f09,1020782]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7 : List (List Nat) := (((((stop_D7x0 ++ stop_D7x1) ++ (stop_D7x2 ++ stop_D7x3)) ++ ((stop_D7x4 ++ stop_D7x5) ++ (stop_D7x6 ++ (stop_D7x7 ++ stop_D7x8)))) ++ (((stop_D7x9 ++ stop_D7x10) ++ (stop_D7x11 ++ stop_D7x12)) ++ ((stop_D7x13 ++ stop_D7x14) ++ (stop_D7x15 ++ (stop_D7x16 ++ stop_D7x17))))) ++ ((((stop_D7x18 ++ stop_D7x19) ++ (stop_D7x20 ++ stop_D7x21)) ++ ((stop_D7x22 ++ stop_D7x23) ++ (stop_D7x24 ++ (stop_D7x25 ++ stop_D7x26)))) ++ (((stop_D7x27 ++ stop_D7x28) ++ (stop_D7x29 ++ (stop_D7x30 ++ stop_D7x31))) ++ ((stop_D7x32 ++ stop_D7x33) ++ (stop_D7x34 ++ (stop_D7x35 ++ stop_D7x36))))))
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x0 stop_I7x1) (LevelN_append stop_I7x2 stop_I7x3)) (LevelN_append (LevelN_append stop_I7x4 stop_I7x5) (LevelN_append stop_I7x6 (LevelN_append stop_I7x7 stop_I7x8)))) (LevelN_append (LevelN_append (LevelN_append stop_I7x9 stop_I7x10) (LevelN_append stop_I7x11 stop_I7x12)) (LevelN_append (LevelN_append stop_I7x13 stop_I7x14) (LevelN_append stop_I7x15 (LevelN_append stop_I7x16 stop_I7x17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x18 stop_I7x19) (LevelN_append stop_I7x20 stop_I7x21)) (LevelN_append (LevelN_append stop_I7x22 stop_I7x23) (LevelN_append stop_I7x24 (LevelN_append stop_I7x25 stop_I7x26)))) (LevelN_append (LevelN_append (LevelN_append stop_I7x27 stop_I7x28) (LevelN_append stop_I7x29 (LevelN_append stop_I7x30 stop_I7x31))) (LevelN_append (LevelN_append stop_I7x32 stop_I7x33) (LevelN_append stop_I7x34 (LevelN_append stop_I7x35 stop_I7x36))))))
def stop_X7 := toC16 stop_D7
set_option maxHeartbeats 0 in
theorem stop_N7 : 1179 = stop_D7.length := by decide +kernel
def stop_P8 : List (List Nat) := [[1,8,4,9,6,2,7,12,3,0,15,14,11,16,5,21],[10,13,32,34,17,27,47,37,45,39,36,18,42,41,43,40],[26,51,29,71,59,53,66,61,49,23,60,67,70,31,124,88],[30,80,78,97,106,95,107,144,20,105,54,33,74,25,77,92],[150,85,139,57,104,140,130,115,184,203,35,137,183,208,344,90],[309,211,113,123,87,190,325,172,312,167,24,164,91,56,68,83],[1170,127,1460,1692,84,204,283,161,197,75,156,314,119,108,117,64],[284,455,911,168,879,405,407,512,289,404,131,471,623,376,750,748],[48,694,426,546,1313,19,515,440,132,1587,69,371,1433,443,134,1448],[327,397,398,265,526,1122,248,1232,259,513,1231,1649,874,1358,237,118],[1539,895,896,388,1397,1404,363,38,1485,1446,1031,1190,1017,141,818,820],[1703,754,726,386,464,62,160,1336,1480,391,381,194,149,1690,142,220],[1280,125,166,1714,528,534,520,1445,1279,1712,1444,422,429,89,128,116],[290,517,401,436,385,607,956,263,1084,225,247,888,252,1720,845,1477],[846,1427,965,1207,802,1242,1001,1239,1359,1414,985,665,1379,1244,616,843],[978,979,638,639,1438,1059,880,713,887,657,1574,589,628,1240,1067,1577],[1037,990,486,991,448,1220,1041,976,1583,1424,992,1222,1042,656,1355,507],[1142,1052,1675,1466,1057,1650,375,993,1044,1356,495,1015,1254,1029,1377,1225],[28,1512,952,1570,1412,624,948,807,525,734,1432,739,1573,1126,1454,1026],[1708,958,960,946,764,919,1501,357,1012,1060,1013,1375,776,581,875,876],[788,1090,1210,1726,744,1490,1000,980,692,1514,591,714,494,1542,823,829],[913,740,278,1396,1349,858,651,793,763,1407,1525,749,1249,1366,974,467],[133,1300,810,1125,558,1106,1530,457,1282,1095,1145,1415,1097,358,1133,1165],[912,1325,1680,815,1374,1491,662,1394,452,935,894,1256,1449,1338,1321,547],[1430,783,1227,1271,1627,719,1203,1019,889,1230,1066,1172,1182,1681,994,681],[1069,1710,1070,508,1129,601,1595,1615,1103,1698,1423,384,982,1482,618,81],[1219,1333,1185,1312,1186,1221,1156,1633,1497,1511,1488,1487,1214,1295,1417,1267],[109,1426,470,485,1339,1529,1495,435,1513,1723,1175,1390,1215,414,1340,1327],[93,1078,1234,1196,286,360,287,387,1613,1608,460,1657,279,415,1684,949],[950,1278,731,761,1540,615,1305,1705,573,944,550,673,883,674,1522,1538],[827,1544,1381,1127,1701,849,975,582,1564,1617,1194,1083,1524,690,1243,1722],[984,1362,634,771,368,1419,1518,1367,695,957,826,789,940,822,1120,1378],[687,732,1566,860,1048,557,808,1436,988,603,1399,798,604,1504,1400,720],[1506,760,1187,565,1611,1654,1422,1253,725,1431,658,902,767,609,981,611],[1139,968,612,1575,923,922,1695,1697,1357,1578,1630,1304,1421,936,576,1603],[577,1251,1645,645,1011,1458,1693,678,842,1276,995,1473,1350,795,1489,1261],[903,1315,568,1385,715,738,1413,631,1416,537,850,1005,772,1006,619,797],[669,914,1008,915,938,580,1403,606,1402,1562,1652,680,209,1563,1590,1410],[1324,1704,571,1287,709,710,1062,831,1036,901,569,751,966,1138,942,1342],[1004,1131,1007,1159,1581,937,466,1101,1226,780,967,1107,1672,1211,785,908],[608,587,781,878,1108,574,1455,729,1519,1457,1543,769,906,1631,523,742],[743,1599,1534,1725,1195,871,1503,961,947,963,951,724,757,882,598,834],[986,677,916,1484,654,1014,1584,917,1074,1047,1314,1508,1224,1721,1527,444],[1709,1728,1158,840,1085,1332,1020,804,590,812,1667,813,778,685,1718,830],[794,686,1635,1636,1559,821,745,647,622,722,1660,1277,1213,1022,928,1053],[833,727,786,1023,931,837,728,836,973,1034,737,900,886,752,627,999],[847,1549,1171,955,705,1461,1297,904,154,588,1548,1360,867,868,1096,1259],[1553,1372,792,964,560,817,1028,1209,1167,799,1050,1098,1236,805,881,930],[835,775,1646,1205,1655,927,1181,1600,1199,989,1058,1018,567,998,970,1027],[682,1659,1075,1061,1033,1283,736,570,803,691,1035,953,782,877,765,863],[1260,1384,1408,635,1270,642,163,1051,135,730,1039,1086,718,787,756,762],[1406,1275,1585,962,648,1046,1223,1206,1116,100,1319,103,1535,1536,1601,1289],[1401,1437,1465,1596,545,465,898,766,1306,1265,1526,1579,1557,1442,1420,1071],[1191,1547,1593,1192,1292,1494,1702,1303,1605,463,1161,1405,1694,1470,408,1616],[918,884,941,1123,527,848,954,921,1114,1498,1392,269,1597,1393,869,1632],[934,1040,1505,1132,1483,1451,1428,1452,1105,1202,1395,562,1118,779,22,1188],[1588,1076,1189,1077,1064,1162,1545,1094,1571,1429,1146,1147,1598,1177,1486,1299],[1257,236,1135,1104,1669,1411,1492,1493,1387,1201,1409,1318,1418,583,859,706],[649,1425,1229,1228,1317,1316,1082,549,1288,1266,1246,1555,1556,1517,1434,1068],[264,626,602,945,1296,1589,1440,768,1198,1250,586,625,1099,1169,1065,1328],[1510,1343,1330,1080,1136,1081,1346,1612,458,1700,1238,1323,1368,1634,1056,1009],[825,885,1173,1674,1676,1111,1344,1389,1462,1678,1148,1516,1149,1150,1502,637],[1025,997,659,1361,838,699,1140,1141,1143,1464,1594,548,1326,1341,1496,617],[561,667,1091,529,530,1463,1592,891,392,893,1670,1294,1063,277,1337,824],[933,741,1467,1679,1157,1322,1241,1113,852,1707,1354,1124,1604,1614,1281,1475],[380,402,1528,1386,531,1658,409,925,711,210,684,791,851,605,575,643],[246,670,1521,563,800,897,1163,620,254,1310,1582,969,1532,519,1245,640],[668,1309,1537,844,708,413,610,693,245,1531,1109,1110,641,255,1290,1311],[1274,702,1711,1602,564,1644,644,707,1565,1618,1716,280,281,796,753,1625],[614,1668,660,1371,274,671,672,228,551,1087,675,939,676,1651,1561,857],[1252,759,1653,1713,1329,1286,1166,1380,653,689,566,712,1032,1255,1569,1382],[809,1476,784,1576,909,972,1262,1055,755,892,697,1152,758,553,1376,1715],[777,584,790,1507,1661,1474,811,417,977,683,597,1054,1447,1471,1348,1043],[595,1263,1264,1160,621,1439,1719,1441,814,646,1291,596,987,636,703,552],[905,926,1551,1285,285,907,862,733,339,924,1550,1302,1021,431,390,735],[1580,983,679,1089,1293,746,873,747,1045,698,1479,1284,1128,666,1130,1258],[866,594,1689,1088,723,650,1235,1622,1640,1687,1607,1610,1073,1335,1208,1664],[1351,1193,1137,1144,1345,721,841,451,864,630,1212,1673,1115,717,1248,599],[1178,1030,1016,1164,1352,1450,1353,1079,1699,1168,899,655,661,592,716,559],[1154,1560,1153,1200,1663,861,688,652,1472,1121,1272,1002,1369,839,1273,1217],[959,1233,1134,1100,1298,1383,1038,663,910,1623,1606,704,578,1373,1609,1204],[1459,1119,1648,1072,1691,1334,403,1301,1269,943,572,1247,929,1499,1363,1176],[1391,1500,853,1010,1183,1469,1398,700,1347,1520,1184,971,870,1370,1456,1218],[1388,1468,1307,1481,1706,1237,1591,1546,1093,1478,1320,1572,1216,1003,1179,1197],[1180,773,1102,521,1435,1443,1727,1155,1453,696,890,1331,600,1724,1151,1558],[1533,1308,1024,1637,1638,1641,872,1688,1523,1092,1567,920,556,585,1620,1568],[1621,856,579,770,613,629,1552,774,806,932,855,819,1049,801,1624,865],[593,1626,1671,1628,1629,1174,1112,1268,664,1677,632,633,1642,1643,1647,1656],[1541,1619,1586,1662,1509,554,555,1665,1682,1117,1639,1683,412,1686,1685,854],[701,1696,828,996,1717,832,1554,1364,1365,1666,1515,816]]
def stop_D8x0 : List (List Nat) := decS stop_W 32 [0x2153d750382161d7,0x1870342192d75038,0x3421750b1d34209,0xd750342147d751e7,0x38215bd750342174,0x21750321ab92d750,0xbd70342175c9038c,0x218a750382192d76,0x2175038c41677034,0x361e421750321d4,0x4209185034942175,0x171970342175c903,0x38211a7520d0382,0x384217503821fa75,0x185c9034216a8190,0x71e42175c903429a,0x13a850342ec17503,0x321ab2a750342ec,0x106d759034209175,0x503421c3d7590342]
set_option maxHeartbeats 0 in
theorem stop_I8x0 : LevelN true stop_T 8 stop_D8x0 := levelStep_fast (nl := 1179) (nx := stop_X7) (decH stop_P8 1045 [0x6262626ec6262676,0xb2688e2678e0968e,0x21961d1f25a2c8db,0xe298ebb2bb22d1f1,0x1826160b8e2061a8,0xae8ed8e87c8e80a,0x92d99d8d80a80a18,0x97999f929f8ef9a9,0x9ee8d0983d1f9989,0x8d09399979e8d290,0x39f999f999f992df,0x92309d53e8d99499,0x9d2c925309d5fa8c,0x2c95d1f4d1f28b20,0x20a6d1f2c9238fa3,0x82fa387d1f2c92c9,0x2c92c9272fa8d1f2,0xf9d1f212fc24920c,0x230d219e4920cad1,0x4d49e92fc1fc129e,0xa9b9fbd4d2fb239d,0xd4d49e919d49b939,0xe3949efbd4d39ea9,0xa9fba93969e19d59,0x9cd1fbd1f65a619d,0x5a65a6e1d26dd1f2,0xe171229279e65a29,0xa9e1c8071899e89,0x229d1c229b9e2057,0x20a272047026bc9e,0x2539d539d5fa58c9,0xd9e0aed1f239d2c9,0xa8fd1f2c92c920a2,0xe1f2c92fa282fa8f,0xef9e119e9e11e1f0,0x901090191c91290a,0x6868e4d676868680,0x9d79d69d59d49d68,0x1f01aed908699d88,0xf4d4901a059492e,0x9d1a02ae490a9dd9,0x9dd949d9c9df4d0b,0xd0591a0f4dd9d492,0x3e1f02c03ae2b0f4,0xe05d04aeaae9d02c,0xaa042bf9d4902b5a,0x5d7ae6aef9d0ad0,0x5d20b94aab902b,0x79129129105d04aa,0x4e1f291291097909,0xf950953291291291,0x53aac5e1f2ac2f92,0x3a2f92f9229535ac,0x921ad8ae3f9093a3,0x6b9ae2f92f92f92f,0xe6b2ad2f923a2b92,0xad3bae5323a33aaa,0x3230b4adcae3bae3,0xb3290b32b383a32b,0xae3dae3a5ad0b320,0x99a899a0bfae33ae,0x899a899a899ac928,0xbe8fa82c92c9899a,0x6e1f2c92c91be090,0xfa8fa89ac92c920a,0x72fa7e1f282c92c9,0xb9e1f8e1f2c92c92,0x9e2db6ad22bedb2d,0xae1f4be093be1617,0x1261616be5be25a2,0x71712621926be1f2,0x7ad1217171717171,0x8dbb2115d218ad09,0xb21272bb7be25a2c,0xe20718be2bb7bb2b,0x26c9263c6271709b,0xa2626bbe09abe626,0x526c9262dbecbe69,0x56451652953b5409,0xebe3b25295452954,0xe510ce9ad53bfbe5,0x9309353b2ce561c,0x934b3209ebe3a2d3,0x2093290934930930,0xce4ce3ce09aad323,0x1291291096ce33a5,0x291ce1f291291293,0x9b49bad39b291291,0xa3b9394b323234b3,0xca3f1d4a25d3b93c,0xce8ce7cebadcad39,0xcef1d3aceca3f1d9,0x3030da0f1dca339b,0x490da0303cce25d0,0x303030da0dadce0,0x817fce11b1ece303,0xe9b2d0bc4a87831,0x902de291de0de02d,0xde996903c3de02d2,0xadde1f61d0ba0694,0xee1f61d290ead29d,0xa0990bdfad002d9a,0xde061dbab2d01bdb,0x2d4ad02bd9902d5,0x61d02d35d6de61d0,0xde9961d3bd9907de,0xfe1f9a2961d9de08,0x1f2969297b299a29,0x697b69299a1f1f0f,0x29cdebdeade095de,0x299a7b697b69299a,0x4907014bd2f1f010,0x7074120241070490,0xdecc0ededde10cc1,0xee5bd040cc0401f,0xc014101eecc041cc,12]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x1 : List (List Nat) := decS stop_W 32 [0x421b9d7703426b17,0xb21750342b217703,0x177034213a77034e,0x9034218985038292,0x1e75903421c9d75c,0x363d421759034218,0x421750321fa99750,0x5037bd42175016d3,0x4217570d03420918,0x77034212a750384d,0x4218bd7703421d9d,0x13a85ac034217703,0x503826b175ac0342,0x8212a7503431d217,0x21650315d4217503,0x8503b0d421719034,0x4216965038c42189,0x42185091e3421703,0x5aa0342175c94a03,0x50321bb6]
set_option maxHeartbeats 0 in
theorem stop_I8x1 : LevelN true stop_T 8 stop_D8x1 := levelStep_fast (nl := 1179) (nx := stop_X7) (decH stop_P8 1003 [0x6bd1ee2ee45d8718,0x5d3f1f2877bd8387,0xf282fa24f1f2c925,0x27955d5796f1f5f1,0x92555d555d8fa8c9,0x793ee09798fa792c,0xa8fa8c92c92094ee,0xd8bd494a494a2c9f,0x28f1f7f1f65d398b,0x4baf1f65d2399f1f,0xbd49b9bf1f99b939,0xee9965ddf1fcf1f9,0xee3965d7ee6ee395,0xbdaee99399ee9bd8,0xd0a8b0a8b0a8b0a9,0x10a29e30d0a30dab,0x9e9ee0a700d0abee,0xdcbd30d0a20abbd6,0xd100d100d1a0ddb,0xa8bbbd5bbd00d10,0x140d1375dceecb8b,0xc2dbce95ddee85d3,0xd8b0a8bc2d4c34c5,0xcd3140d3fbdcbeb,0xcd2cdcbc2d30a1cd,0x140dc2d40d3112d3,0x61964b6353c2d40d,0x161ef1f65a6eceee,0xf68c2fe1fe0fefee,0x196102f8c002fff1,0x958c616163fe8c6,0x5454fe1576525754,0xcd53953955fe3954,0x2f7b5619566fe514,0x7b297b297b297b20,0x98de7b297b297b29,0x2f9a297b297b7fe0,0x197b402f29ba2930,0x69299a29502f6929,0x697b0299a2907b0,0xf02c08fef9499a29,0xd09fe3a5cd02c602,0x9d9dd9d49f9afe6c,0x3ab90c9ef96bbfef,0xf802f6cd49b9702f,0xe24926cd033a0902,0x27249efedfe27cf,0xcd7cd07042292057,0x39b9397192047028,0xe9cd394939dc3949,0x291000f719000fff,0x1291c8e291491291,0x937100f399329129,0x310d300f0b200f39,0x5d22b2490b399399,0x5a5d5aaa5da02f2a,0x2b2400f492295a5d,0xf22b2aa2b9500f2,0xf80a182aa4aa60,0xcd83acd187b5d877,0xab02ffa1fa1fa87b,0x9800ffa21fa1fa1f,0xdc02f2fa2fa900f0,0xa2e02fd02f20a2d2,0xd2dc92509d2d282f,0x82c925d2d5d2d8fa,0x2c9095909a00f8fa,0xdac92fa8fa8c92c9,0x6a3da49c00fb00f,0x322d493daccdd00f,0x7323f02f73e00f6a,0xdee22d112f012f23,0x2f312fb9212f6a30,0xd7512f6ab936a341,0xf612f22dc5de9322,0xdc5df00f03030712,0x49019010f0303f1,0xf30cb3019049110f,0xd019019912f01812,0x9210f1a12f22d022,0xde410f1191310f11,0xfcd5aecd1191dcdd,0x2f06949dcd191dcd,0x99e0ae10dd069b1,0x5d710f69610f510f,0x69991202c12f149d,0xf810f1699969d5d,0x9e8ed5d69a10f091,0x10f1d5d699969996,0xdd119c10f15a119b,0xdd4dd3dd2dd16c11,0x9d10f61dd1911dd5,0x239e12fd12f64964,0x9629e10f62c63929,0x229396e5d26f12f2,0xd35d161f5d3cc98b,0x2f4c022f26d16d06,0x61619a36d15d3c12,0x422f322f616222f1,0xb23b289096522f4c,0x2f23b22923b68963,0x20ff10f09614962,0x123b2621120f23b2,0x5025220f04902616,0x6722f0490495cd07,0x20f02c050320f107,0x98bc950601505054,0xc9520f8b6ddc98bc,0x820f720f8fa8620f,0xfb20fc9a20f920f,0x822f1491fa8fa8c2,0xddd20f1191d20f39,0x8dd7dd59197dd597,0x19dd592594b59459,0x919596e20f591659,0x4b0d459659259195,0xd030f8a46df20fea,0x6dadd446d130f446,0x230fe2da22f922f4,0xf4b0d8a4eab0dea,0xeae2db0d4eabdd33,0xfe2dea49430fdfe,0x4b9b22f8a4630f53,0xfe2d24e2d8ab948a,0xf22fe22f2d22fc22,0x32f032f24932dcdd,0x49232ff2dea430f1,0xf930f830f730f32d,0xc30f49b30ff2da30,0xf2df30fe30fd30f]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x2 : List (List Nat) := decS stop_W 32 [0x6b1ab753903413a7,0x75034218ab985032,0xd0342175903e9421,0x68539034212a8525,0x342168503e9d421,0x85c903e94218570d,0x421b985c9030a421,0xc8504217c2a75038,0xd93826503420917,0xd8217503e921ab75,0x8a85082921650326,0x9034216853903421,0x219975042180d65c,0x1759034216759034,0x390384218503e982,0x1fa8539034211a85,0xb1d3421685390342,0x8219975038216750,0x850321d421998503,0x409175c90342192d,342275]
set_option maxHeartbeats 0 in
theorem stop_I8x2 : LevelN true stop_T 8 stop_D8x2 := levelStep_fast (nl := 1179) (nx := stop_X7) (decH stop_P8 1076 [0xd06a56d040f349da,0xda303d3499bbad66,0xedd6a3da03d49ddd,0x496a300cd03d3493,0x1914903d49e9303d,0x83791198ede140f1,0xbcab9ca5bca5b819,0xafdd5b4a5bca8955,0xca3ca0ca09ca35bc,0xfdd89d0ed5bcafdd,0x69ba16919240f690,0x196919169019340f,0x20d1ed440f471969,0x719540f494b94494,0x640f59540f2ed2ed,0x59740f459ab4590,0x4ab591959ab59859,0x959193ed590593dd,0xd44ed940f840f591,0x8596ae30f598595e,0x5985919591959859,0xd902590d9590a40f,0xb40f59059059059,0xa95905905971d0d9,0x9c40fa959a959459,0x9a9594959a959b95,0x59a959497ed6ed45,0x8ed71409139159a9,0x139176d39d40f9ed,0x91218717817aed8,0xf21e40f24ce1714,0x12172171712171f4,0x92092092b099b092,0xa1092092091092b0,0xaa2b092b094a091a,0x2b092bbed09c0d09,0xc0dced092b092b09,0x250faa150f050f09,0x7c0d26d094093909,0xf86d419350f332f,0x3947197819784745,0xa04903a043948784,0xed03aded0490b903,0x650f3a0550f3a0e,0xf1eed03a0750feed,0xfd0fdfed7950f850,0xe174beee7e1d2fd1,0x3fd7a50fe1d98e2b,0x50f81b8198198e1d,0x7c25a8198198019b,0x5a2850f7c4fd27c2,0x32f1d50f2c50f5a2,0x61632f532f219624,0xf6ec13d732fec261,0x50fe50f62932f832,0xf61968c160f060ff,0x626c32f8cb32fa32,0x95b6a360f8c260f2,0x5b6a596a06a096a5,0xf5b6a23d6a5b6ab9,0x23d6fd5fd5b6a460,0x69d830f5b55b75b7,0x5be96ab95b6a023d,0xf559560f23d5b23d,0xa594b59259459660,0x4b592592591a5981,0x9660f598fd47fd59,0xd429d5949fd760f5,0x9860f1abfd5949af,0x197a60f591a960f5,0xc60fa60fb60ffae7,0x6290c29229272292,0xc5ae230f29129629,0xcfd09fad1613c290,0x1f5d293c29efddfd,0x42d4ab2d0e929616,0x9e60f42d0d60f290,0x29052dba0690a906,0x42da0de952d0d32f,0xa9ffdefddfdc9d0,0xf60f052d00ebab2d,0xd010ea942dcdebde,0x16d070f42d042d9f,0x52d20ea90170f52d,0xf152d270f07fea9,0x9470f15a13fd1937,0x119130e119130e01,0x9da8aea09da0930e,0x40e095a09da570f0,0xea09ea50e56d095a,0x5a09ea09ea09ea09,0xf0950d60e092909,0x3909870f8a770f67,0x929095a09109fb09,0x98a09109150d06d0,0xa09290950d09e960,0xa098a098a098a098,0x98a092098a092098,0x95091909198aedd0,0x8a70e09e32f970f0,0x9b9098a80e09209,0xd03092909209d98a,0x3030d9303034996,0xd9307cd3a70f03bb,0x93737b70f3830323,0x99992da932909320,0x98a939a98a979a9d,0x2d39a979d9a990e0,0x9d9a9d990ea0e099,0x9090ea959a939d9a,0x1f32f4a33d0e90a,0x10a90c70f10042f2,0xfda90d9e90d0d5a0,0xe70fc50f0d70fe91,0xe5a33d0a9fcdf70f,0xfa9060f1fed0db0,0xd0d180f4be078e08,0xc2d0d4dda90280f,0x20f212720c272c0e,0x24920c70c20c3aef,0xee0e40e09d0e171,0x7a27171f5dd10f2f,0x7a2947a47a4ea7a4,0xaea7a2297a47a294,0x7aea7a380f47aea7,0x7a47a480f2947a29,0xf410910947a47a4,0x2091910f810f0958,0x1091091142f09109,0x680f0097091d8d09,0x1e011e301e50e66d,0xf301bd43d496fd2,0x980f96d880f8ae78,0xf242f49b80fa80f,0x8d3e80fd80f43dc8,0x41e031e43d4970ef,0x49e0d043d4905ed3,300093]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x3 : List (List Nat) := decS stop_W 32 [0x21a1e75034217c68,0x54a034219bd85034,0x42192d7703421897,0x85aa034219985903,0x40d17530d03426b1,0xa850321ab6750382,0x34211a75c9034218,0x2175903421fa7590,0xa2d034217530d034,0x9421750b1e342175,0x75034214b7570d0e,0x6b1c3d85034219bd,0x85035d3421750342,0x6b17c75390d93421,0xa850357d42175042,0x3421850357d4213,0x85903426b175394a,0x4209175c903426b1,0xa85c9034eb218703,0x34212a75c9034213,0x53903e94218590]
set_option maxHeartbeats 0 in
theorem stop_I8x3 : LevelN true stop_T 8 stop_D8x3 := levelStep_fast (nl := 1179) (nx := stop_X7) (decH stop_P8 955 [0x6d086d1a01af80f0,0xd51e01a0a6d01a0a,0x342f1491a6d01aa6,0x9161e4161e119119,0x8908908908961e1,0x8905c892890895c,0x90f85d898b53d89,0x3b290f190f0a890a,0x490f6189120f390f,0xe89690f590f16897,0xd8b71e8928928971,0x1e3b520f71e53deb,0xc1eb1ea1e91e1618,0x19a4cdd1e3b89589,0xf69895891689616,0x9710f890f1691979,0x7a27a26916901916,0xa22b7a27a27a2b0d,0x9990f47a22957a67,0xf27a2b7a27a2b7a4,0x4692927a267a8a90,0x746948469469cc48,0xf0d542f442f12169,0xf5ab90f15a1642f,0xc90ff0da8e1f0dd7,0x794a63d0e9d9f0d1,0xd9e1e1b080779708,0xb63d079079e9d9e9,0x65e1e0590e1ef1e1,0x6565856585656565,0x899d5655b5d90f65,0x6296296296565856,0xe092bd629629629,0xba29bb29615d2961,0x29bb291296e90f29,0x961603c29061293c,0xf140f410f1460d12,0x410a0f41f90f1f90,0xf9c842f742f102e,0xf41460d1460d11a,0x60d47460d4712e2a,0xe9c259124159419c,0xf122e6a143a0f12e,0x19c22e6a174494a0,0xf089ef9e169499c,0xf06932e0696a0f5a,0x694942e890f69942,0x2fb17a0f0580ffb1,0x9fb69d8e42e69201,0x42e6970697fb6906,0x819839a42f849819,0x43948a0f19394719,0x943948350fb42f78,0x1d6262cc42f64961,0xe601d49a0f6d42f0,0xbb201d6aa0f01d9b,0x2bb2b926e42f2492,0x5c23096325c2bb26,0x9694849c46926360,0x9148469469484691,0x1ca0f09ba0f12912,0x29129181d1da0f29,0xada8ada0fd8adaeb,0xeeb8adaea0febda8,0x8a730feb8ab6d21,0xeb8afb8a08a1eb8a,0x6debe9b6d8aeb8a1,0x42f197fa0fb6debb,0x86d22e471978749f,0x1514394878439478,0xb2295151cb2cb2cb,0xf0979140d12cb2c,0x212cb2090b0f7904,0x40d1152f052f240d,0x5cb525cb795240d1,0x511d511d511d511d,0x957911d79511d579,0xe019057957957957,0x5c590491b0f05952,0x10590590930f590,0x490190190192b0f,0xb0f5909a590e9019,0x9fde1a0f16919693,0x69ffdba0bd691916,0x3131373231369191,0x7bd83138252f3132,0xb0f4b0fc6d387313,0xc6d62ef930a85d35,0xec6d91e3c6d59d3a,0x83d3720f73d35d0b,0xf3a839ae6b0ff9d9,0xe352f73d30a387b0,0x52f73d4c32ad4c72,0x31e0a3a382ef9c94,0x2ef90a30a30a83d3,0xa73d3a3a2ebc5ad9,0x95a00f373d800f3,0xb0f10970927fd095,0x9efb7ee6ee097098,0x949092092552f094,0x99b0f091dbd09390,0x3173732309119091,0x53535652f3232b2e,0xf313cd53ab0f5319,0x69ba695319319bb0,0x4ed3bd169191cb0f,0x1906919169c2e20e,0x9093d41ed2edb0f0,0xf070708ed590590,0x59093de2ec30feb,0xb90b906a93df80f,0xfb0f93d093d0707]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x4 : List (List Nat) := decS stop_W 32 [0xa42175c9034212a8,0x719590342175c900,0x91ab7f9d5903421,0x8abd590342175032,0x21c1e6503e98c421,0xa8503421b91a8504,0x821da6503421b9f,0x421754a038c42185,0x50342189b9874a03,0x421898503e9d4217,0x3903421898503b0d,0x9185038c4212a85,0x703e942175034942,0x4199750d93421b98,0x2a87034216753903,0xe9421b98503421b9,0x917503821db7503,0x54a03421b9850382,0xc4218a850341b967,0x42167c9032165038,20603]
set_option maxHeartbeats 0 in
theorem stop_I8x4 : LevelN true stop_T 8 stop_D8x4 := levelStep_fast (nl := 1179) (nx := stop_X7) (decH stop_P8 1058 [0x1591597592594159,0x1591bcd594159759,0x54121d2409159759,0x1409121d2291ce21,0xc0f221d0c0f25ce4,0x93cc9299a2127411,0x99a070f6de096692,0x93c29ba752f299a2,0xa296696699a293c2,0x6852f2969299a299,0x2f299a299a291929,0x29b52f299aa52f95,0xa29270f9de097b69,0x97b6929bac52f299,0xa299a7b2969297b6,0x52fd52ff94af9299,0xc0f9983e963d34ae,0x4c0f3c0ff2e1b382,0x2e1b63d311e1b993,0xf52f299af2e9930f,0x69299a29f60fba29,0x62f2969297b697b,0x162f299a2919297b,0x15c0f3949391262f,0x2f39239139712139,0x7398398397139136,0xa09209462f749719,0xaa09aa09aa09209a,0x9509aa09aa09aa09,0xf09aa09f909aa091,0x913e09aa03e09562,0xc0f3490493234b34,0x4b3230303030306,0x9ec1930303030303,0xf8c0f7c0f6261971,0xf2626d6d9c0f080,0xf03034b3230d6dac,0x3030303223e32662,0x333e5c53d53d8b30,0x30a95d30abc0f316,0xdcc0f9dd43e5c895,0x6896136316319ae6,0x894c3c9893538961,0xa0ca04a0490c934c,0x3e01ca1504a53e04,0xfca0309dc0f04906,0x63e0d0ffc0f0ec0,0x2c2d9273e063ec1e,0xd9229205050762f2,0x2d92079079d92d92,0x205902d92d9272b9,0x92893b891d0f0989,0x3d0f1892d0f68968,0xf5895895db89db89,0x589589589589390,0xd0f6a0590904966d,0xa3d0e96d0f5d0f04,0xa3d83eb3d0e9ddd0,0xda1ea30f0503b03b,0x906a7d0f013ed0a3,0x3138d0fa3d0a3d01,0x831838862f383238,0x3e3ac9d0f3ac5383,0x3f91ad36b0de3ac9,0x96b3ad0f3a3f9329,0xf6bbd0ff8e36b32,0xe172e6b3a3e3a36b,0xe2ea2e7cd0f80ab3,0x821d7da0f8d3ec3e,0xbaaeb9beb8787aed,0x3deb4aeb1aaebaae,0xaa9b2fdaa9bdd0fc,0xaa0aae3eeb9baa9b,0x7a4aa09aadd0faa4,0x47a4497a56d4ed0f,0xd3d492bf9d96d47a,0xf5fd8afd0f40eea,0xeacfdd3d4983e4fd,0xd2ef3ed3dea497cd,0x3d49d949d3d498a4,0x1e0f0e0f62d5949d,0x9f983d7962d95d59,0xe0f1a859f6d2e0fd,0xc594c598590a5983,0xcd79abd0a62d8594,0x2d79d1a62d04ed91,0x962d16d1beb1e596,0xa7924e14ed9920f5,0x934e0a5983d790a1,0xed9594ee79d9e0a5,0x91a59c3ea0dbfd44,0xf200f0b59900f1a5,0xab0bab0b030b04e0,0x35dd0bab0bab30b,0xf00bca3c2e73e0b,0x70b907070b90760,0x95e0f049007d0b9,0x3007dd3e09ed303,0x2c0e0c207d0ca07d,0xa62f2962f1219626,0x5a2950f0c20cb62f,0xf7e0f5a6e0f1612,0x19e0f8e0f2f70fe7,0x3d0fed4af94a2616,0x64e254ec62f10e93,0xf62f1e62fd62f20,0xf70d5a01ae0f991,0xd6e0f0b90fce0fbe,0x5a33d001e5a099ec,0x7c0f99e50ffee70d,0xf70dde0f3be068e,0x303070d2dd990ee,0x3030303030304a3,0x90590c80f49072f3,0xf49fe0f0e3d4905,0xb0ebed0e3d0e0d40,0xf0f0ede3e0f1e59,0xe5900ee3d00f0f0,0x6ed590e3d34e03ea,0x565856565e3d51e0,0x9d5b65656565655b,0xf0f681f0f59fe65b,0xd2f0f99d73cddbd2,0x3f0f0cee6d24cd9d,0x77bdc20fc936d2c9,0xe84ebfd74e5add8d,0xc95f0ff6d24f0f3c,0xff40fbcd7aedc92,0xf7b5d27f0f1c0f6f,0x19c92c92c92c98f0,0xc0faf0f4d0f9f0f7,0x72d71972de]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x5 : List (List Nat) := decS stop_W 32 [0x21fa7503426b1898,0x750d9e942175c903,0x2091fc750342167d,0x4217503421bb7503,0x4a034212a85036d3,0x89854a03421bbd85,0x3b2d4217503421f9,0x18503e9421c0d850,0x42893a7503e94eb2,0xb7503e94213a8503,0xa03426b185038214,0x4217503cbd421754,0xd0d3420918593903,0x421750341d421750,0x75030a4217503c2d,0x4213adb85034eb16,0xd85034213a3c8503,0x413a675034213ac1,0x2d8520d034217503,0x421f9654a034219,0x503421992a85]
set_option maxHeartbeats 0 in
theorem stop_I8x5 : LevelN true stop_T 8 stop_D8x5 := levelStep_fast (nl := 1179) (nx := stop_X7) (decH stop_P8 846 [0x4bd139272f172f14,0x4141bf0f11914494,0x9bf0f1390a0f1191,0x5702721c94e21911,0xaad207042299ad20,0xf0193fd12720470,0xcf0f11911916c1cf,0xd92c23e372f02c0,0x90b901a0b9fbd949,0xf1a0df0fd90a4e4,0xd949d9ef0fa4e01f,0xb472ff9a4e0fb1a0,0x1f06ff0f060f96,0x4e03de17d0101f3a,0xb0d08201f3a80d9b,0x3a04401f301f17d,0x7db0db4e0980fb0d,0x2d572f217d043a01,0x8a2ea2b928a24923,0xea2ea249c4e2f2d2,0x29532d532d58a32d,0x2ea2ea2ea2ea2492,0xa598aeb0ff2d501f,0x69d4e370f601f128,0x91690e4e1491240f,0x915945919f4e6911,0x9159159159195915,0x8959195915915945,0x8948948919894f4e,0x5e19891989189194,0x1f901f801f701f0,0x91672f39180d191a,0x11905eb01f180d11,0x6976919119119119,0x69769d01f7ac01f7,0x8697872f772fe01f,0x3969196939694939,0x3986939693983969,0x9601f13913913969,0x9391f01f39493911,0xf39191391972f394,0x495391011f391011,0xf0195194991d5b3d,0xf05dce91db00f010,0x195211f349549111,0x1935411fb01f311f,0x5195325e515eddd0,0x9519319025eebd53,0x1e4ea72f01025e1,0x611f0490511f0191,0xb72f65a601511f01,0xfd50f6c72f01d62,0x1d811f180f711fde,0x1d6911f01db8e60,0x1313131319a11f13,0x13b11fd72f3102e3,0xf849819b11f19313,0xaba8198198019e72,0xfdba31ddac11fbad,0x96a0927dade1bdc,0xcba27d0927d0927d,0x6d09b30fba29ba3,0xba69ba4ed6a0d11f,0xa0937d19ba6ae11f,0xa37d0937dbae9ba6,0x9ba35e29ba9a37db,0x21ff11f3aa945e9,0xd90d9990d121f994,0x94421f321f221f60,0x9393a45ea80f60d9,0x86949869221f9949,0x9855e521f697699c,0x86939621f69dc694,0x49697c40f6976949,0x721fdae697f72f69,0x76f0f697821f860f,0x82f49e969769769,0x9a9a21f921f3965e,0x9e49e949e9a0d493,0x975ea965ea0d8bd1,0x9abda0d3965e7fd3,0x495e515a0d85ea93,0x4545182f1519fc51,0x54545451fc5cb525,0xf50e9a5e0e9cee54,0x50382f10190cb282,0xf00f0505012d482f,0x54ab5e04a50525d,0x5ccec5d05050505,0x79b21fe9a1d79e95,0xf7949e912d490a9,0xe110fa1d0a947d0b,0x15ee912d9ce8ceec,0xcd12d0479c5ea979,0x2db2db12da94a901,0xc2492582f409645c,0x682f2126461e6d25,0x10f5a0f010262726,0xac3d782f0132e015,0x2f16c10d09010109,0x16c80d6c19982f88,0x6d0fd21fc21f320f,0xf4fe180d0d0fe21f,0x82f313690f80df21,0x138313732313231a,0x3acd8318313]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x6 : List (List Nat) := decS stop_W 32 [0x16d3d8503421d1e7,0xa8703421b9750342,0x4e3d216503e9421f,0x4216850421e1e650,0x854a034211a85038,0x1e421754a03421fa,0x16503421e0d7503f,0x5034240d17a90342,0x21dbd850342f0d17,0x3401d2189854a034,0x50d1750342fb1750,0xa850329421750342,0x2091fa8503420911,0x685034211a685034,0x39038217503421fa,0x892a850384209185,0x342091ca8503421,0x218a998034219c65,0x8503420918a85034,0x42132d65034218a6,3]
set_option maxHeartbeats 0 in
theorem stop_I8x6 : LevelN true stop_T 8 stop_D8x6 := levelStep_fast (nl := 1179) (nx := stop_X7) (decH stop_P8 1109 [0x4cfb4c3910d74919,0xfb10d7194971910d,0xe404b82fa9410d39,0x9031f2a12e4079d5,0x2a4694131fa97946,0xae60f079c70fa21f,0xd231f0a4792a4792,0xaaa0a500f2b0a57,0xb0af3d0a20af90a8,0x357d89daa57dced2,0xff3d26d0957dc1e,0xd84e13e2b34e0aa2,0x9aaf3daa3aad3ec0,0x91391f3d09f3daa0,0x1397121391839173,0xc82f149310f39839,0x331f8b0f167dd82f,0xe82f749719bee67d,0xf2d90d94a04de9a9,0x9792090179d9431,0xad9e9d0d091a9102,0xee0ea9dd90d9e91,0x531f7949531f079f,0x9d0dbed0904d047d,0x8fdd98ada9d9a9d,0x731f631f04ed0dd9,0x7da31f931fa9831f,0x6516dbbed0d0fb07,0x6565156515656565,0x95643e56509b31f5,0x5905965905905905,0x769590590594b592,0x92ff82f697694969,0x2f9287d192f26970,0x542ea2292fb9271a,0x87d51a587dd92409,0xd924091a4d922954,0x1d14d21a476df6d2,0x1dce0f2914dc31fb,0xe31fd31f14d4c0f4,0x92fead29041ff31f,0x41fb1d2941d492f3,0xee80fb1d97d241f1,0x41db1d2997df5ee5,0x941d2941d2941d29,0x300f341f592f2ad2,0x792f692f750f441f,0x2f62c62697d2997d,0x5a6a92ff0d992f89,0x541ff0d8be6f0d46,0xe9a7d006e4af0d6,0x920c92f2b92f794b,0xe92f99b904bd92f7,0x2ff92fb7d4904ab9,0xd16e1b0f0990790a,0xb7d040b31f9979b7,0x3030b7d04990bc0f,0x641f049030304a30,0x9049741f03030303,0x941f6a0841f090e,0x111f0c7da41f801f,0x841f0c7d05b3d0e9,0x7d06a0101a2f503b,0x20c090f2a2fc7d0c,0x30d0cc0e30d95e0c,0x94a2f3a2f1610c1b,0xde9d6a2f5a2fadd8,0x1b6130d0c1b30dd7,0xd41fc41fed0fb41f,0xe41fd7dcfe30dd7d,0xeb5ee7de9d7d6161,0x73925239754a3926,0x399a2fb98a2f7a2f,0x939e9b9397aa2fa9,0x41f3953989c1de94,0x5395a989c1d39a9f,0xfa9391e0fc1d3989,0x9871987819c1d051,0x151f819ba2f84981,0x9819050f731f670f,0x2fda2fca2f251f81,0xd3a08198198e5dea,0x793a29a3e3a290f7,0x1924d3a43a03a03a,0xd24d2bd3a7ad5195,0x93a293abd0fd934,0xe0924d29351f24d,0x732092e24d3a34d7,0x303036e34937323,0x2909387373230303,0x91a01ab91a790323,0xd091af934d19519b,0x1a01a7977d1a044,0xdc5e75e44d1afb1a,0x934d1a44d10e1a8a,0x344e44d1a44d03e0,0x303030323ea303ea,0x3030303034971d0,0xddaeada5a0308cd3,0xf5ada50d451f5a0f,0xf50f0fe50d01e7e0,0x1711f090098c0f6a,0xf50dcdd5a2fa2f5a,0x1f5a15a3dd6a0551,0xae95a50d195a6a65,0xa99751f50d5a50d5,0xff9e904d4a3af94,0x93e60f929f90299d,0x9860b2f290902909,0x70d29851f70d0989,0xd50e090404d0e0f9,0xdf97ad99f999f904,0x1f62e70df970d03a,0xb51f99a51f151f95,0xabe70d040f7dc51f,0x191d51f39119135d,0x51f11914ab4e51f1,0xf01973e3ed14141e,0xb2f790799946e1b2,0x1f9990d04990a3e2,0xe02c0fae0f061ff5,0x161f866e56e90d4d,0x201f361f261fad0f,0x90dab461f9909980,0xb80fab79661f561f,0xb2f29090d7b0f56e,0xf294976e35e4b2f3,0x1f7b2f6b2fc4e5b2,0xf2976e49761f2976,0xa0f76e861f54d751,0xd498d0f3b0f560ff,0x4d2954d2954d2954,0xfa40f961ffb0f295,0xf56565856585a61,0x656565656564ae03,0x90996849d586e5fd,0x99099499b946e99b,0x96e994990f7d9979,0x61f5b61f7e964d99,0x61f96e5b997101fc,0x59d64d6fd5be31fd,0xb9a90a9b9a94096e,0x90a9895894a64da9,0xa90a94a9a6e5bb9a,0xa6ea94a9077da979,0xed5b64d86eb9da9,0x6269a8b9a079da6e,0x170fd11f7de69669,0x6696692626e61f]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x7 : List (List Nat) := decS stop_W 32 [0x11a6570d03421b98,0x5c903421d1d87032,0x342185390321ab7,0x34218953d85ebd4a,0x9850342189fbd850,0x426b168503426b19,0x17503421b3d68503,0xcd3421685034cb2,0xa685034213a99850,0x4218946d85034213,0xdb75034212a68503,0x75034213c7503421,0x20913a8503421c1d,0xc750321abb975034,0x4218992d85034210,0x98503420912a8503,0x421b9850b1d3421b,0x75034277d175c903,0x421891a8503821b9,0x1850342189fa8503,0x91b3d850342096b,328514]
set_option maxHeartbeats 0 in
theorem stop_I8x7 : LevelN true stop_T 8 stop_D8x7 := levelStep_fast (nl := 1179) (nx := stop_X7) (decH stop_P8 1064 [0xd3ca0bf61f3ca3ca,0x5de4d70b3ca3ca6e,0xe2cdcbd697c9b5d4,0x7b20fc915d2d1e43,0x92c913e44e80e92e,0x309309c92c97c97c,0x309f930930923f9,0x5f0f09323209fbe3,0x9071f3aa0c0fe40f,0xb2f1bea1bdaeada0,0x171f1bda1bea82d8,0x59082d11e1bda82d,0x2d71b7271f1b81b0,0xf82d1b82d1be91b8,0x89049371f52e0861,0xf0108909b2f8905c,0x90e90e9019019ab2,0x9b6e06bb2f8909a8,0x890890cb2f101968,0x1f10471f603b8902,0x9d4e891989089057,0x9891939896c19893,0x8939891198919893,0x2a41714147418939,0xa141412a41712141,0x4b9419f41f416bd2,0xb9419794b9419419,0x9fcd44940671f2a4,0xe12e449792affd07,0x4794494494492a0e,0xa9794a94b94dc4a9,0x9794a92a4621fa94,0xa979a92affe1ed4a,0xf08da5e4a4794494,0x50894ae90c6e771,0xbcd6e680f099871f,0x92064e2db2f894b0,0xb98999b904beb2f8,0x89eadfb2fbc4904a,0x905b0fbc08950599,0x31f1a01a0bc971f9,0xae6e01a0e6e0b901,0x95e51519525e6e01,0x7525454511954519,0xbd54545454545175,0x790e9b5e04a0e90f,0x790790790790790,0x90490790797ceccd,0x9790790794907907,0x19ca893953e894a8,0x9894a39890c2f189,0xfca89a71f3989493,0x939c71f901f89b71,0x9598939893989398,0xf59b959a9594959b,0x9597a959459a9051,0x5949459a9d71f59b,0x4dd485e59059d5e4,0x259a95945920e059,0xf21c2f127fc2120c,0xc1cb20cfc3c2f2c2,0x947d7956d09791f,0x4a2fc1fc175d2cb2,0x2f5739e918d3908d,0x76c2f52395c2f24c,0xf993977c2f99b939,0xd39ac2fb99c2f8c2,0xcc2fbc2f74df1d25,0xd39993943953944a,0x3959957974da1d66,0x94993985d74d3945,0x4aa7d79e7de974d3,0xb979779279279779,0x8ddac5d0b9077970,0x928d07907991de92,0x5d28d07957957957,0x4a0e904a028d0409,0x79cadd00f079079,0x1f790e904aa5e079,0x31fdc2f01190cbe7,0xb71b9b1b2b1b790c,0x9b2bf71f1b4a1b81,0x30f1e1b9b1b2b1b,0xb794a18d79e9f71f,0x9b9794b792792794,0xde94939e9b939a93,0x39081f220f79e9d1,0x79d1ddc0ff6e3979,0xfd1d39479181fa9,0xf391d1d394a93929,0x19281f10dd391ec2,0x9ac3d610f6a0f391,0x939119139139139,0x1f3139139139110d,0x971f0b30f61f3038,0x81f30b3bd02dd399,0xed38441f0b389984,0x9809ca09ca093995,0x9ca099909809ca0,0x930939ca09caa0e,0x9309309323f93093,0x930b09581f30309f,0x681f821f39ed84e0,0x490b71909c60f3ca,0x9c0b490bb90b9c0b,0xf0b79c0b4c0b4c0b,0xa0b8a0f7197ed781,0x15aca5a15a25a9b5,0xb2b9b5ac0d5a4a5a,0x160f2feb0e5a2fd9,0xf811f090099c0fca,0x5c0d5ddca0c0d881,0x5656565656515651,0x5656516565181f09,0x502cb6e060702d1e,0xf107607502505016,0x40981f4505050f21,0xbd079ecd419871f,0x497941948419482a,0xa81f792a5bd2a0f4,0x948141f2a4841948,0x9420d49947944944,0xcd440f499794b949,0x9947b81f794992a9,0xd241f2a4c81f994,0x47949941]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x8 : List (List Nat) := decS stop_W 32 [0x9156d85034920917,0x3420966d18503420,0xe17539034217c850,0x5034216a75034202,0x4276d17503429a17,0x6850342fb1998503,0x42180d75034250d1,0x85034210c8985c90,0x8c4217503e942189,0x3c85034199675903,0x3903421750342091,0x342897508421da77,0x854a03e9421854a0,0x893c854a03cbd421,0x507b421897503421,0x97c8570d39034218,0x670321996503421b,0xd9342091850421da,0x16854a0342199850,0x93903421854a0342,0x54a0342f0d185c]
set_option maxHeartbeats 0 in
theorem stop_I8x8 : LevelN true stop_T 8 stop_D8x8 := levelStep_fast (nl := 1179) (nx := stop_X7) (decH stop_P8 1041 [0xfe81f0acd81f0ac0,0x81f00d2f7954efc2,0x7e07e01de6bb61ff,0x11f091f0f97927e1,0x61f161f191f021ff,0x79391f291f6b01c2,0x1c07e0780f1c0790,0x6b042d2f1d2f796b,0x36e0f906b0403d2f,0xa0ad04d2f3a06bf9,0x902f971d06b5d2f2,0x2a0292a0361f3a0f,0xe09904a6d2f0f902,0xd090d0f97d2f7937,0x1f79090d8d2f2a5b,0xf2a080121f990809,0xd591f08a07908491,0x38d08a691f019038,0x55e08a08af30f08a,0x98a61f38d038d08a,0xdb8479ad2f9d2f81,0x498949bd2fb2e892,0xed2f3bdbdd2fcd2f,0xfdb84ddb3bdb161,0xb84d8dddb6ad3bab,0xf791fcae161b9e3,0x4d9ad3b84d581f76,0xa2d484d61613f0f8,0x409b2e4a2dfd2f09,0xdd90f3aa2d891ff9,0x924991f94d5fe4a2,0x93ab94f96ba91ff,0x2f0e2f94d1c4f9b9,0x4f9093a4f91cf91e,0xdaadf994dafdb91f,0x94d3a4d40f4f0f94,0xecc4494494b94719,0x1947ec91fded4747,0x57a51b56529547e7,0xa52957a57a57a57a,0x542e2f56514b5297,0x9e939e91f5d91f7a,0xf395398939e7de93,0xe939e9c1d39a9031,0x1d39e939e9b21f39,0xe2f4e2f3e2f3979a,0x1f39c1d396e2fa95,0x981d2970e0fc1df9,0xce29654672946542,0x297071f296ce4722,0x1f18d04902978f0f,0xf00a1fa9031d0fa7,0x1d02c0d1d1a1fa01,0x1f0d1d0a90105019,0x39139190fd1d0521,0x13912a1f39119391,0xa1f3913913919d4e,0x29ba297c29ba3912,0x96291293c29c9dba,0xd9296161ef0fafe2,0x40fd948df91f71d4,0xf4a4d4943a1f1a4b,0x9d948d47dd41fd91,0x990f71d44a1f1a44,0xdf0ed9a4d7ae380f,0x4d57e448d86e1a48,0xe24ea4d8cdd9efda,0x9f6e0990a4d1a467,0xf08e2f990f97e2f7,0xbe2f2acadae2f9e2,0x1f79a1d04a08d0bc,0xf2a0061f99001fe8,0xea0cd0a79074d5a1,0x5977e69d8a77e60e,0x1f0a8b0a77e0aa1e,0xf5906d09597a1f6a,0xe31e0af3eea0a820,0x501f0a74e80eea3e,0xa80a8a59e2e31dea,0x98a5970a8a8a1f0,0xc0ac980a590ad959,0x9629676ec60ac4e4,0x6296931f09b51f62,0xe296296d6d9a1f29,0xe05e87e1950d6ddb,0x6e019040504b4d97,0x45051989b4d91d0,0x51904190b4d53d5,0xf019010b4d190b4d,0xaa1f010190101aa1,0x19010ba1f019010,0x9c6e899b89ba1f01,0x91999893bce2f893,0x2f899b3989de2f18,0x918d741f39899aee,0xa1f701f89ca1f998,0x939893989398939d,0x941fca1f391987e8,0x1f2d0f570a1fb71f,0x72d196c196c19747,0x395398987e311f19,0x39895391972d3919,0xf36a72d19490f72d,0x37360d781f36aea1,0x6a521f36a36ad30f,0x310d5960d36a39c3,0xaa0cc0aa0961f59,0xa1f0aac91f049049,0xfa1f00b1faa0aa0f,0xe41fe91f20aa51e0,0x1b1f745d2758d75d,0xf6d530fa90f2e01f,0xbd0a58dc92c9480f,0x1e33e58d49d758df,0xa76bd620fc9f5d28,0x2c924e14ef3e82e0,0xc9727c9acd7b3ec9,0xf870fc51f7197c92,0x229272292250fa31,0xafed3a771f2b1f4a,0x3ae9c4d4a3a4a3a4,0x2f3a13a03b1ff81f,0x31f5b1f4b1feb1fe,0xa03ac4d21eeb3a4d,0x323163534b1f3a43,0x34b35350f2f32add,0xe926e0563133e532,0x9e90490e90590590,0x5905904916e05905,0x53db3db309309590,0x30b09791f306b1f3,0x9323731cb91f31c,0x7377b1f3838ed74e,0xb60f36a8b1f3721f,0x90932091c3231c37,0x5c1f2f306e00932,0xa02f2fc3d0490119,0x3030303a7d371f09]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x9 : List (List Nat) := decS stop_W 32 [0x2199685903421b97,0x75034cb209185034,0x2161cd8a90342091,0x520d4a0342185034,0x3421750342091898,0x503e94209185012e,0xe0d85390b1d34218,0x3421899985034216,0x7d17503421896850,0x6503421ca7503428,0x34297d175034279,0xc1d854a034209185,0x342122e754a03421,0x3d1750342132e750,0x3421fa2a850342f,0x1a85042e3e942185,0x4eb21fa85034eb21,0xa85034213a1a8503,0x2942165034213af,0x2161d75082942175,0x50342153d75034]
set_option maxHeartbeats 0 in
theorem stop_I8x9 : LevelN true stop_T 8 stop_D8x9 := levelStep_fast (nl := 1179) (nx := stop_X7) (decH stop_P8 954 [0xaba68dba29ba9bba,0xdba29ba4aba69bac,0x8d00ebac0d9bba78,0x968d0968d09ca096,0x8dc2eca0e61f26d0,0x42478d0978dca097,0x4874742465424747,0x1fa94494a9c41f2a,0xe4492a6aebdd4d0,0x494494492adfd79e,0x4e2a794494494494,0x9d6e2b1f08d04a01,0x90ff0f890d81f509,0x93e09b1fbc0f51f9,0xbc046e990f97954e,0x9b1f014d04b0fdad,0xbe0f851f5a1f014d,0xfd61f5b1f03c0f79,0xea7e4f2f2adad3f2,0x29291f7941df5ee5,0x41d301f79290391f,0x21f321f491f0401f,0xb1d661f561fab1f4,0x80fb1d079079bc2a,0x79079079b1da7e0d,0xe5f2f7904351f09e,0xf2f2a0406f2f2a72,0xd4a94b92a048f2f7,0x94a92a1ed4a9797e,0x9a92a4bb1fa94a97,0x48dd894894792a47,0x891cc0f892895c89,0x964198969f2f8916,0x9394a3949394a398,0x993979f10ff6e394,0x7ed21fcb1f399f0f,0x4a394ac6e394a39b,0x93b39db1f5394a39,0xe39041fb7e391993,0xf7194971999b7e91,0xb907eb1faae0af2,0xfc7e0b9070b90707,0xa0f41e37e0490341,0xc7e030c7ea2e303b,0x96afb1f096a09099,0xa0929098096af8d0,0x95909396a098096,0xa9096a098096a098,0xf2f4d94092909809,0x4cf2f1a4d9afd40b,0x7d52abddef2fdf2f,0x40c1f1a4d942d948,0xd60fd9431f921f2a,0xf2ad942a41aed92a,0x1e9d52ff2f5252e0,0xf4549539130f5165,0xc21f157652575081,0x3957e83e53954545,0x191d0da0da081e5,0x49a1d0d7e0a90105,0xf0af0fa9079020f0,0x7e15e0d7ee21f1c1,0xe9e1491a9b1ed7e5,0x32e149790f69281f,0xd69ab691491690dd,0x81f8694969786920,0x650f86966eab90dc,0x3f103f003f51d49,0x3f503f403f303f2,0x803fc00fb3d703f6,0x1f51d49903f31dda,0x1da70f6b1f970ffb,0x40fea1fdb0f7a1f3,0x9353e9b499b691f9,0x7073b90732323734,0xf493e7e4a39bb93,0x30231fe7e35353fe,0x11905c2c1f30e7e0,0x309a0f31fc3d09b0,0x8908926e0303030,0x1fa7d91d089da0da,0x4981988908908964,0x96984819819a03f8,0x397697697b03f694,0xc8d29bb29bb69769,0x349349c03f3b6ebb,0x90bb29d03f3bbf7e,0x23293263bbb9363b,0x2932293063efe5c3,0x62926305c94e3293,0x1831838313732932,0x6939693983969383,0x69739693969dc398,0x910900d091096939,0x900d0900d0900d0,0x109175e091091091,0xbd09139e095ee00d,0x9523c1f39549395c,0x5395119e03f54954,0x9575331f15257539,0x15751539559e8ee3,0xe00f515041540575,0x2cd51c5eedd51ace,0xf3490f7e32f03f32,0x34b30303030304c1,0xc13dec3030303032,0x1f113f013fb913de,0x8c150f831f770fa5,0x13fb95c1f8c13dec,0x613d6413f8c313f2,0x631f09951f629629,0x61968c6c1f296296,0x2962968ccbe29629,0xf7d6296296296ec6,0xbb296e4d29677d09,0x613f1276513f2492,0x393b2396123b2bb2,9750]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x10 : List (List Nat) := decS stop_W 32 [0x4218a7503421fbd7,0x50342cd21fa850e9,0xcd13a8503423cd17,0x75038c8217503423,0x26b1fa850342104d,0xfa85034217975034,0x4214cd75034273d1,0x85034213a4cd8503,0x252e17503426b13a,0xd750421f98975034,0x342156d75034215c,0x6d17503414d21750,0x50e9426b17503426,0x4921650e9421b3d7,0xd17503426cd17503,0x3421c0d75034273,0xa2a85034eb212a85,0x8190382165034213,0x421bbd750d934216,0x175034218afa8503,0x59c90342]
set_option maxHeartbeats 0 in
theorem stop_I8x10 : LevelN true stop_T 8 stop_D8x10 := levelStep_fast (nl := 1179) (nx := stop_X7) (decH stop_P8 854 [0x1986c713f8498198,0x8198198198398198,0x9181980819819819,0x2915915975929592,0xf813f81985913159,0x1011908198019913,0x107c1f0107c1f019,0x7c77c4fd27c27c20,0xa0f27c2a9d5a25a2,0x7171df0f8fe27219,0x189a13fcb7ccb7c2,0x89b13f11d5cd8916,0x9e5d89c13f11d23e,0xfdcb7c497ce5d892,0xcb2ae49cb420f7c4,0x2989629896161a9e,0x31813132d13f3189,0xde13f549da313831,0x5cdd2f13f5254b51,0xe95dab906ab9551d,0x49da35e023f31dda,0x71f51d451f570fda,0x3d52e460fea0fda1,0x6a551d49c11f31db,0x31d6a1f551d551d5,0x32349031d840f6a0,0x3234b3030303032,0xf819830323030303,0x581984819223f123,0x454519519408e519,0x5454545451195195,0x1f4b919419794194,0x941941908e41948c,0x941948c1f4197941,0x8e423f323f119147,0x6c1918e19118e411,0x71fa41fda1f3997e,0x1571f3d0f511a1fc,0xc191523f3916c80d,0x39197e411f6c80d6,0xf80d39153980d395,0xf623f69769769590,0x245d697694797723,0x92726b2d922c823f,0xf9206b923f22b2b,0xd96d040422920505,0xf210f08e12040271,0xeb981f119188da11,0xbd02e149188d671f,0xa23f6988d19188d4,0x94bb23f869dc692c,0x69398dcc23f69cc6,0x83a0f69498697698,0x7819769786946949,0x3949397192edd23f,0x9483973943983949,0x64e2ace71f1cac83,0x1f3b1facf23fe23f,0xf2de6bdb1f2c1fc6,0xb81fa81f1c21ca91,0x6b27e17e880f1c6b,0x1cf9bfe133f2033f,0x1f100feb1f233f6b,0x6978694969550f48,0x2c00b1f8694969cc,0xf3c1ff7e02c333f0,0x9c1f1a07bed94c1,0xa0b94d920e90f98d,0xd998dd9490d9b901,0x998d6c0f36e01a04,0x433f39198d041a0d,0x449391242391e4e4,0x1dc7449449474149,0x470f1611f4f01f39,0x391340fdc394b50f,0xe414391ac1f45c0f,0xfdc3941dc5e0f37,0xab1ab1ab1dc394cd,0x1ab1bc1f1191533f,0xee191ab185eab1ab,0x13191bc1fabfbaba,0x9cc1f128e31633f3,0x13191313dc1f3131,0xc8b63131313dc1f3,0x66dd733f8ba50f63,0xe0f16169e0f2c90f,0x33f881f280f551fe,0xf3fe260f6933f28,0x1f66be288eac0f36,0x6a33f16161e1d291,0x9d33f2c33fb33f62,0x11a411a01a4ac4de,0xd1ae938eeb11a01a,0xa41ae91ae91ae91f,0xa01a38ee3ec4deb1,0x3f849819838e1a41,0x56581984819819e3,0x656565659c1f5b58,0x613c29db68656565,0xba29991f9fd4ad09,0x129616136d293c29,0x2962919296ec1f29]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x11 : List (List Nat) := decS stop_W 27 [0x1d4216503421d3d7,0xd75034216c1d8504,0x500a42165034217c,0x4212a750342cd217,0xa850342e1d1750e9,0x290d17503462e212,0x5034290d12a85034,0x15d2175034e3d217,0x503b2d4219985038,0x916750342192dfa8,0x342091a7d850340,0xfa850342f3d1fa85,0x9038217503472e21,0x3421f9770382165c,0x9985034209199850,0x34209168503e9421,0x168503c2d4216850,84142402]
set_option maxHeartbeats 0 in
theorem stop_I8x11 : LevelN true stop_T 8 stop_D8x11 := levelStep_fast (nl := 1179) (nx := stop_X7) (decH stop_P8 729 [0x6948699c86920d69,0x271f651f149186d8,0x1e11f48e7d0f2b0f,0x1f48eb70f7b1f149,0xe9048e55e4a0f18a,0x2a02a02a02a16e0,0xa02a0e9e7d02accd,0x2a02a02a02a02a02,0xd697f33f69496979,0x5d69769476976981,0xfc1f21dbb0f9b0fb,0x81dec1f6fee20f69,0xeae143f043f6921d,0xd81d681f960f8b1f,0x81d721d7f0f81d21,0x976937243f694969,0x97858e6976976976,0xf1cc1f6978693986,0x1491343f69f4eb10,0x381f16911916c28e,0x91694e0fd71f640f,0x48469486920d4691,0x8e3543f443f14869,0xd1ffcec10f13ab2,0xf20dd51f310d1f1,0x49319913232313cb,0x1991320dab399373,0xd31320dd5e740f3,0x450f99358e1700f2,0x8e8694694946920d,0x1491484694846945,0x9119167d743f643f,0x43f843f65a667d11,0x96029208e0fa43f9,0xbe6e1d26b43f2962,0x87a877a297a22905,0xf7a182987a297a29,0x8c43f481b1f294a1,0x91092d43f091097,0xf391097092091091,0x109109109a10f7a0,0xe0d49079079e0d0,0x3d7933d04da1dd6e,0x90b2de0d64dc4d06,0xb4e71d27e1ad07e7,0xea7ee0d49056e45e,0xe0d0fb34d92d79f5,0xed0b90e0d0fb083d,0x9cd0990f9e43f79d,0x7191f790bcf43f2a,0xb1f2a0461f990990,0x6592905979010da,0x2959059059094e59,0x905904b592959059,0x301c3d932905905,0x93d9303293030303,0xb2db329322936382,0x1711c2db6ad2db7d,0x25a2891f8fd093ad,0x12717136d2dbe10f,0xc98b2721927fc1f2,0x2541f66ddc98b78b,0x4e60e62e161675d,0x51f6c1f6c92c9ced,0xe6d2e4d9a1f5c1f2,0x961619a28b2aa0f6,0x8498198c92c9626c,0xb1f819819819053f,0x819fc0f1c1f5d0fc,0x4d942499b41f4819,0x4c01f994494d94d9,0x9d0e4652a0ad330f,0x864d9424d92afad7,0xa79449422a4292a4,0x4153f17a139182e2,0x1876d630f3917121,0xe7ac1f144917a139,0x7817b3e813967ed2,0x790794907907901,0x49066ea90d917e79,0x9079079a0de5e2a0,0xc1f080790790794,0xa8d0bb1fa9080a9,0x9059253f0a8d3a1f,0xa8d0590a8d3e0f5,0x8d070b9591f76d07,0x59ca0f0b8d67e0b,0x9b8d0590b8dc3e59,10]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8 : List (List Nat) := (((stop_D8x0 ++ (stop_D8x1 ++ stop_D8x2)) ++ (stop_D8x3 ++ (stop_D8x4 ++ stop_D8x5))) ++ ((stop_D8x6 ++ (stop_D8x7 ++ stop_D8x8)) ++ (stop_D8x9 ++ (stop_D8x10 ++ stop_D8x11))))
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := (LevelN_append (LevelN_append (LevelN_append stop_I8x0 (LevelN_append stop_I8x1 stop_I8x2)) (LevelN_append stop_I8x3 (LevelN_append stop_I8x4 stop_I8x5))) (LevelN_append (LevelN_append stop_I8x6 (LevelN_append stop_I8x7 stop_I8x8)) (LevelN_append stop_I8x9 (LevelN_append stop_I8x10 stop_I8x11))))
def stop_X8 := toC16 stop_D8
set_option maxHeartbeats 0 in
theorem stop_N8 : 379 = stop_D8.length := by decide +kernel
def stop_P9 : List (List Nat) := [[16,12,15,8,31,33,7,4,217,215,324,222,166,264,218,228],[105,254,395,106,27,29,107,711,37,926,917,47,824,281,45,70],[285,164,908,370,209,468,14,246,95,339,92,78,67,389,80,606],[356,150,255,74,738,752,905,790,885,886,792,902,77,899,41,791],[888,869,870,858,880,361,868,183,245,615,558,682,777,654,794,445],[628,578,553,847,640,798,274,624,801,698,616,705,691,838,706,686],[799,687,744,702,774,701,830,614,66,637,765,61,666,631,670,694],[728,699,645,638,836,639,822,677,829,619,809,585,586,922,562,690],[649,831,582,552,673,700,775,708,38,697,597,667,626,646,625,595],[621,411,661,875,707,689,608,819,563,559,684,695,627,602,561,704],[641,636,604,634,671,650,579,635,656,901,657,617,676,674,675,921],[655,611,588,672,644,567,632,622,678,786,642,770,834,849,781,924],[839,820,592,925,741,733,787,737,748,898,772,835,850,782,783,763],[764,928,789,726,739,855,749,750,825,717,793,766,833,771,844,804],[805,761,762,846,797,280,712,723,710,796,802,803,818,767,722,724],[871,889,890,745,916,882,877,900,570,571,862,864,863,865,860,895],[896,810,660,857,854,596,892,878,853,715,613,730,903,685,769,568],[609,560,583,598,554,599,813,800,876,751,591,713,653,629,703,557],[587,630,688,550,914,569,725,551,897,683,580,680,773,589,681,590],[573,811,574,812,776,623,732,679,906,816,633,814,758,915,720,651],[612,643,564,815,759,904,620,692,848,743,785,842,927,731,837,755],[778,856,756,843,648,663,826,727,718,845,742,522,840,784,821,696],[806,566,891,807,714,808,729,918,768,852,841,753,883,610,647,827],[757,788,817,795,693,607,779,780,828,709,719,884,923,740,716,861],[721,894,665,851,594,659,603,887,565,652,658,664,581,618,593,754],[867,760,866,823,832,605,662,572,919,859,920,879,893,872,907,555],[913,746,747,584,556,669,668,734,881,874,873,735,601,600,736,577],[576,909,910,912,911,575]]
def stop_D9 : List (List Nat) := decS stop_W 29 [0xb1d3421750321ab6,0x34217503421b9750,0x217c770342165390,0x17570d0342175034,0x1650382165038c42,0x75c9034217590342,0x5034216750342199,0x1e3421754a034217,0x4217503420917504,0x1750342189750d93,0x342192d7503e942,0x21b3d7503426b175,0x2175034218a75034,0xa75034211a750384,0x5034eb217503421f,0x34212a75034213a7,80]
set_option maxHeartbeats 0 in
theorem stop_I9 : LevelN true stop_T 9 stop_D9 := levelStep_fast (nl := 379) (nx := stop_X8) (decH stop_P9 1134 [0xd20d10d200d54545,0xd270d60d50d40d30,0xd90d08bd1260d80,0xbd9bd1d0dc0db0da,0x3bcbd02bbbd0d0da,0xd2b04b039dbd010,0x1d01d2b50d3bf0de,0x51d041d4b31d21d1,0x4b81d71d61dc0d3b,0xd1dc1db1da1d91d,0xd22d12d02df1de1d,0x2d52d42d32df1d30,0x72d49fbdebd0506,0x2da0d22d4992d82d,0x1cd0cd040c2db2da,0x3d03df2de2dd2d49,0x494cd013cd2cd01,0x23d5b5cd49049059,0xd5b53d15b43d433d,0x47cdb96b6cd73d63,0xd2db3da3d193d83d,0xd49cd8cdb991dc3d,0x914d104df3de3dd3,0x21ccdbcdb9acd1b,0x34d24d127b18dcd1,0xb54d17bd1d44d13d,0xdb1d74df2d64d127,0x4d20994d1284d0ec,0x18bfcd08b0a4d408,0xe4d9bd4dc4d8bb4d,0xdd005d404f4d040,0x5d115d9b2dd1dd01,0xd4dd3dd35d5459b2,0xd65d55d245d6dd5d,0x8dd7dd19f0d75d12,0xdddcddbddadd9dd2,0x995d285dfdd19edd,0xb5da5de4dabf3d51,0x41de5d72dd5dc5d2,0xabf5d2ab1ed0edc9,0x3edc96b2ed16d06d,0xdc94ed2c936d226d,0x6d456d46dd96ed5e,0x796d86dd976d1d96,0x406d698ed7edd9bb,0xb2dc6db6d1a6d05d,0xb707aed9ed71dd6d,0x3d69e9e94690bedc,0xeddedcedf6d1e6de,0x691fd0fd1db7fede,0x79eb73fd2fd79694,0xd0c75fd4fd1fb704,0x9899fd8fdcb7fd6f,0x927d17917d407d07,0xd404a5d8947d37d7,0x87d77d82d67d0157,0xd1a7d83d8997d489,0xccfdbfdafdf989b7,0xdefddfd2a391a0a1,0x20e110e2c00ecbff,0xdc7d0f959040e30e,0xd2a75df7df9e7dd7,0x38d28d18d08df940,0x7d77df4d02ae5d59,0x5951d1a0a58d48d8,0x5978dd6d68db0d2a,0x544d98d74d88dc3d,0x2a8d37dc4d3c3a3a,0xe21d28d52dc8db8d,0xe1c80e070e60e50,0x8d86d3cd8d23c4a9,0x3d4ac0eb0ebba0ee,0xee0ed0e09d2f8d6,0x1e1202024a54a4cf,0xe41e31e5c21e11e0,0x65d29d5c19d06c51,0xc8d49d39d5c20d5a,0x5a591a0ad5d3959d,0xca1e91e81e71e61e,0x1e1d1e7cc1e4b1e0,0x22e12e39002ef1ee,0xa92d79d69d67d05a,0xc6d89d90d5a391a0,0x9d64da9db3d3999d,0xd032e1235d1234db,0x12c9d01d08d32d39,0xe3a5c9d52e42ed9d,0x2e92e82e072e6c62,0x2e8cd2ec2eb2e6aa,0x23e13e03ef2e29ce,0x6a3ae9d57a43e33e,0x59d0ad2f9d47dd4d,0xad26a7a31d38d62d,0xad73d7a2ad96d6a1,0x5d6ad5ad37a4ad23,0xd9d9c3253e3270d8,0x5d326d83adf8d7ad,0x83e73e063e7ca7d1,0x2da9d39ad28ad303,0xa93e38a38a1d88de,0xaade6d38a38aac38,0x94d2832099a304d8,0x1b3e05a3e08329a3,0x5d30aad3ec3e0290,0xc5daa0adb8d10d5,0x13a3daabadb6d301,0xbc3bae3e3ba3aa13,0xba3ba00d45d3cad0,0x3e31b5d29f9da8d3,0xc14e04e7c3031fbf,0x3157d032934e24e2,0xdada6d32948d69d0,0x924d1318ad393d29,0x12cc54e44e129212,0xc9ad1cc58d079d10,0xca4c9cdc2120bc2c,0xd42d49d227db4d12,0xaead76d12ca11d18,0x616456ca7ad253dc,0xda64e617da4d465,0xd02d29d36306ebda,0xad624654619e0df7,0x4e643d190bd66d4f,0xc6b4ea4e194e84e7,0x8cdad4e6bbdac4ed,0x1211963636be4e19,0x1bd299dbac10fbdc,0x991add8d2fad12bd,0x61d68da2d89d1f5d,0xf4ea9991d3d99199,0x7015e0c7a98c705e,0x5e1ac7e9435e25e0,0xd44bd3bda9ea55e4,0x2ade8da9ead1a90b,0xbad1dad97d416dea,0x94ea81d78dc2d99d,0x505050ea5bd1aade,0x85e75e65e0ecc7d0,0x2ecfcb5ea5e095e2,0x23dfc3bd46dec1bd,0x5efa505fc6bd25ad,0xe2bcf5eebe5ed5ec,0x46e36e6c26e16e06,0x5050b76e66e1c56e,0x9d02cad07d0fae9d,0xd2fa0be7dd7de1d1,0xd33d0b4bd56dfa2b,0xc86e31b30b7bd26a,0xea6e03096e2c31b4,0x189a31dbc6e313b6,0x80d95d7bd6bd3093,0x6d094ad09d31b31b,0x3db9d31b7d25d33,0x95bdf6d309c1d98d,0x9354d19a314d0]) stop_cfg stop_I8 stop_N8 rfl (by decide +kernel)
def stop_X9 := toC16 stop_D9
set_option maxHeartbeats 0 in
theorem stop_N9 : 29 = stop_D9.length := by decide +kernel
def stop_P10 : List (List Nat) := [[31,38,33,576,577,573,558,550,566,572,563,567,559,557,561,570],[564,571,569,565,553,562,552,551,574,560,575,554,568,556,578,555]]
def stop_D10 : List (List Nat) := decS stop_W 1 [84099606]
set_option maxHeartbeats 0 in
theorem stop_I10 : LevelN true stop_T 10 stop_D10 := levelStep_fast (nl := 29) (nx := stop_X9) (decH stop_P10 37 [0x1291909827065432,0x9998979695949039,0xa0af9e901d9c9b9a,0x6a5a4a3a2a11]) stop_cfg stop_I9 stop_N9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_I10 (by decide +kernel)

def T_raw : Nat := 18398672841199596403
def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [14]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 6) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_129717__k13
theorem PEqualNP.Outside.V_meta_129717__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398672841199596403 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398672841199596403 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := ⟨PEqualNP.Outside.V_meta_129717__k13.upper, PEqualNP.Outside.V_meta_129717__k13.lower⟩
