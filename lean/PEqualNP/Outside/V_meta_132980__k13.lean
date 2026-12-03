import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_132980__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
abbrev LN := List Nat
abbrev LLN := List (List Nat)
abbrev L3 := List (Nat × Nat × Nat)
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def q0 (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem q1 {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (q0 d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, q0, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem q2 {u d} (h : allowed u d) : allowed u (q0 d) ∧ q0 (q0 d) = d := by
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
private lemma q3 {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma q4 {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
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
theorem q5 {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem q6 (a : Sig) : nrm false a = a := rfl
theorem q7 (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem q8 {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem q9 (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem k3 {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem k4 {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact k3 h
  · exact h
def k5 (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (k5 d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [k5, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [k5, bit, ite_true, BitVec.getLsbD_or]]
theorem k6 (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (k5 d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply q5
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (k5 false) one
  | .or => xs.foldr (k5 true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def k7 (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := k7 w (nrm u v)
private lemma k8 (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply q5 <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma k9 : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : k7 w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def z4 (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma z5 {u w a b} (d : Nat) (hd : allowed u d) (ha : k7 w a) (hb : k7 w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    k7 w (bin d a b) ∨ z4 u w (bin d a b) := by
  have rz : k7 w zero := Or.inr (fun h => h.1 rfl)
  have ro : k7 w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := k8 a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := k8 b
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
theorem z6 (a : Sig) : nrm true a ≠ one := by
  intro h
  have := q7 a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem z7 {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (k5 d a b) ∨ z4 u w (nrm u (k5 d a b)) := by
  cases u
  · have e : k5 d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := z5 (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [q6] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := k6 d a b
    unfold Repr
    rw [eq]
    exact z5 e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨z6 a, z6 b⟩)
theorem z8 {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := k4 hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma z9 {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact z8 (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem v0 {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [q9]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma v3 (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ z4 u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (k5 d) (if d then zero else one)) ∨
      z4 u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (k5 d) (if d then zero else one))) := by
    have unit (v : Sig) : k5 d v (if d then zero else one) = v := by
      apply q5
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (z8 (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (z9 w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact z7 d (z9 w i) (z9 w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact z8 (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, k9]))
    | cons i l => exact v0 (z9 w i)
private lemma v4 {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : k7 w z ∨ (c = 1 ∧ z4 u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := q3 h z hm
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
private lemma v5 {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := v3 u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : k7 (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ z4 u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := v4 ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma v6 (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma v7 (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, v6]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (k5 false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (k5 true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma v8 (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, v7 i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def v9 {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if v9 a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def j0 {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ v9 v ∨ (u = true ∧ inv v ∈ pool)
def j1 {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, j0 u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ j0 u bank a ∧
      j0 u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : j0 u bank a) (hb : j0 u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : j0 u bank a)
      (hb : j0 u bank b), motive p bank h →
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
theorem j2 {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem j3 {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem j4 {R} {a : Wire R} (h : v9 a) : v9 (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem j5 {R} (a : Wire R) : cost (inv a) = cost a := by
  have : v9 (inv a) ↔ v9 a := ⟨fun h => inv_inv' a ▸ j4 h, j4⟩
  by_cases h : v9 a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬v9 (inv a) from fun x => h (this.mp x), ite_false]
theorem j6 {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : j0 u bank a) : j0 u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (j4 h))
  · exact Or.inl h
theorem j7 {R} {a b : Wire R} (op) (h : v9 a) (g : v9 b) : v9 (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem j8 {R u} (op) {a b : Wire R} {bank}
    (h : v9 a ∨ v9 b) (ha : j0 u bank a) (hb : j0 u bank b) : j0 u bank (combine op a b) := by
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
theorem j9 {R u} {bank v} (w : Wire R) (h : j0 u bank v) : j0 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem y0 {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : j0 u bank a) (hb : j0 u bank b) :
    ∃ q next, Reach u roots q next ∧ j0 u next (combine op a b) ∧
      (∀ v, j0 u bank v → j0 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : v9 a ∨ v9 b
  · refine ⟨p, bank, hp, j8 op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : v9 a <;> by_cases cb : v9 b
    · simp only [cost, ca, cb, j7 op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬v9 a := fun h => c (Or.inl h)
    have cb : ¬v9 b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => j9 _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem y1 {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : j0 u bank a) (hb : j0 u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ j0 u bank x ∧ j0 u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, j6 hu hb, rfl, j5 b⟩
  · exact ⟨false, inv a, b, rfl, j6 hu ha, hb, j5 a, rfl⟩
theorem y2 {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : j0 u bank a) (hb : j0 u bank b) :
    ∃ q next, Reach u roots q next ∧ j0 u next (comb d a b) ∧
      (∀ v, j0 u bank v → j0 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := y1 hd ha hb
  rw [e, ← cx, ← cy]
  exact y0 roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem y3 {R u} {goal : Wire R} (nc : ¬v9 goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : j1 u bank ws) :
    ∃ q next, Reach u roots q next ∧ j0 u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : j1 u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := y2 roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : j1 u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := j3 a (kept kb b rest) ka
    have hlen' := j3 b rest kb
    rw [j2] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [j2, j2]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem y4 (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem y5 (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem y6 (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem y7 (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem y8 {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem y9 {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem x0 (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma x1 (a b : Sig) (U : Finset Sig) :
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
theorem x2 {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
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
    have bm := y9 kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := y9 ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [x0, x0, er]
      exact x1 a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, y8, y8, y7] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem x3 (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← y4 (neg (table f)), y6, y5]
theorem x4 (d : Bool) (f g : Wire Row) : table (combine d f g) = k5 d (table f) (table g) := by
  apply q5; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem x5 {u} {bank : List (Wire Row)} {a} (h : j0 u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply z8
    cases b
    · exact Or.inl (q5 fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (q5 fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := x3 a
    refine Or.inl ?_
    rw [← q9, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem x6 {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, x4] at sub
    have rep := z7 d (x5 ha) (x5 hb)
    obtain ⟨k', S', hk, run', sub'⟩ := v4 (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def x7 (a : Sig) : Bool := !(bit 0 a)
theorem x8 {u} {w : List Sig} (h : w.all x7 = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact q8 (by have hw := List.all_eq_true.mp h a ha; simp only [x7, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem x9 {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : x7 T = true) (nR : roots.all x7 = true)
    (h : Reach u (roots.map observe) p bank) (hit : j0 u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := x5 hit
  rw [y4] at hm
  unfold Repr at hm
  rw [q8 (by simp only [x7, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := x6 h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, y4, List.map_id']
  rw [e, x8 nR] at hs
  exact hs
theorem h7 {u T k S} (h : Live u T k S) {r s : Row}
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
theorem h8 {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := h7 h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem h9 {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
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
def g0 (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → j0 u bank (observe T) → L ≤ p
def g1 (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def g2 (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem g3 {u roots T L} (hp : proper T) (nT : x7 T = true) (nR : roots.all x7 = true)
    (essential : ∀ a ∈ roots, g2 T roots a)
    (noRun : g1 u T L roots.toFinset) : g0 u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := x9 hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact h8 run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem g4 {v : Sig} (hv : proper v) : ¬v9 (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply z8
    cases b
    · exact Or.inl (q5 fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (q5 fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def g5 (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem g6 (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem g7 (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def g8 (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem g9 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem f0 (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem f1 (w p : Nat) : g8 w (Nat.pow 2 p) = w.testBit p := by
  unfold g8
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [g9, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [g9, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply q5; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact g9 a b _
  by_cases h1 : o = 1
  · subst h1; exact f0 a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, g9]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, g9]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem f2 (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem f3 : W full = one := by
  apply q5; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem f4 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def f5 (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := g0 u (f5 R) (W T) L
def f6 (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (f5 R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev f7 (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ x7 (W T) = true ∧ (f5 R).Nodup ∧ (f5 R).all x7 = true ∧
  (∀ a ∈ f5 R, g2 (W T) (f5 R) a) ∧ proper (W T)
theorem f8 {T R E} (h : f6 T R E = true) : f7 T R := by
  simp only [f6, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ f5 R, g2 (W T) (f5 R) a := by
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
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [x7, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [x7, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem f9 {u T R E K} (hB : f6 T R E = true) (h : g1 u (W T) K (f5 R).toFinset) :
    LowN u R T (K + 1) := by
  have b := f8 hB
  exact g3 b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem c6 : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def c7 (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem c8 {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem c9 {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (c7 ws a b d ka kb).length ≤ cap →
      g1 u T (cap - 1) (c7 ws a b d ka kb).toFinset) :
    g1 u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := q3 tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, c8 (hn.erase _) b, c8 hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [x0, x0, er, he, her]
      exact x1 a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := y9 kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (c7 ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, y9 ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (c7 ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := q4 tail
    have len : (c7 ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def p4 (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem p5 (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((p4 rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [p4, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem p6 (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (p4 rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [p4, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ p4 rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [p4, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem p7 {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((p4 rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((p4 rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [p5, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, p6]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem p8 : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (p8 h)
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def p9 (l : List α) : List (List α) := grp16 16 [] l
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
theorem m5 {l b : List α} {x : α} (hb : b ∈ p9 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def m6 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem m7 {l : List α} {i : Nat} {x : α} (h : m6 (p9 l) i = some x) : x ∈ l := by
  unfold m6 at h
  cases hb : nth (p9 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact m5 (p8 hb) (p8 h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem m8 {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
theorem m9 {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := m8 h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => f4 (h2 x hx) (h2 y hy) e⟩
def r5 (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, g1 u (W T) k (s.map W).toFinset
theorem r6 (u T k) : r5 u T k [] := fun _ h => by cases h
theorem r7 {u T k D1 D2} (h1 : r5 u T k D1) (h2 : r5 u T k D2) : r5 u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma r8 {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact f3))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem r9 {u R T E K W'} (hB : f6 T R E = true) (hI : r5 u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply f9 hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [f5, List.map_map, Function.comp_def] using this
def d0 {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem d1 {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (d0 rows) = kept k (d0 rows a) (ws.map (d0 rows)) := by cases k <;> rfl
theorem d2 {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    d0 rows (comb d a b) = comb d (d0 rows a) (d0 rows b) := by unfold comb; split_ifs <;> rfl
theorem d3 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (d0 rows goal) s (ws.map (d0 rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, d1, d2] at ih ⊢; exact Run.two op hd ka kb ih
theorem d4 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬v9 (d0 rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : j1 u bank (ws.map (d0 rows)))
    (hl : ∀ q bs, Reach u roots q bs → j0 u bs (d0 rows goal) → L ≤ q) :
    L + mass (ws.map (d0 rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := y3 nc (d3 rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev d5 := Nat × Nat × List Nat × Bool
def d6 (u : Bool) (R : List Nat) (T : Nat) (s : d5) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ f5 R, j0 u (roots.map observe) (d0 f (observe a))) ∧
    ¬v9 (d0 f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → j0 u bank (d0 f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def d7 : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && d7 xs
theorem d8 {l : List Nat} (h : d7 l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [d7, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def d9 : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => d9 vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem qq0 (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem kq0 (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    d9 vs w r < 64 := by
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
theorem zq0 (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (d9 vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [d9, ih _ _ hni, f0, qq0, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem vq0 (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (d9 vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [d9, List.getElem_cons_zero]
      rw [zq0 vs _ _ v hv_not, f0, qq0, hw v (List.mem_cons_self ..), g7, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [d9, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [f0, qq0, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def jq0 (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  d7 vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := d9 vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem yq0 {u R T E R' E' G d L vs w flip} (_hB : f6 T R E = true) (hB' : f6 G R' E' = true)
    (hL : LowN u R' G L) (h : jq0 u R T R' G d vs w flip = true) : d6 u R T (d, L, vs, flip) := by
  have b' := f8 hB'
  simp only [jq0, g6, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := d8 hnd
  let f : Row → Row := fun r => ⟨d9 vs w r.val, kq0 vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ f5 R, j0 u ((f5 R').map observe) (d0 f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : d0 f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, c6 ⟨vs[j], hi6⟩ (f r), c6 ⟨j, hj6⟩ r]
        exact vq0 vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : d0 f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, c6 ⟨i, hi6⟩ (f r)]
        exact zq0 vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, f5 R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : d0 f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact g4 b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : d0 f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => g4 b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact j4 hc)
  · cases flip
    · have obs : d0 f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : d0 f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := j6 hu ha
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
def xq0 (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => xq0 u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def bq0 (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := d0 f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, j0 u bank (RF f v)
theorem gq0 (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem fq0 {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [gq0, gq0]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem cq0 {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [gq0]; exact Nat.zero_testBit _
theorem pq0 {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem mq0 {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [gq0, gq0]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem rq0 {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : v9 (RF f v) := by
      rw [← fq0 dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, cq0]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, pq0 dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem dq0 {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : j0 u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← fq0 dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, cq0]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, pq0 dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, mq0 dom] at e
    have e' := j6 hu e; rwa [inv_inv'] at e'
theorem qk0 {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : j0 u bank (RF f a)) (hb : j0 u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ j0 u next (RF f (nb o a b)) ∧ ∀ v, j0 u bank v → j0 u next v := by
  obtain ⟨e, he, heq⟩ := f2 u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, y7, d2]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := y1 (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => j9 _ (hP v hv), ?_, fun v hv => j9 _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem kk0 {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : j0 u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, cq0⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem zk0 {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (xq0 u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => j9 _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := qk0 c.1 _ _ ho hr hP (kk0 hP c.2.1) (kk0 hP c.2.2)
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
def vk0 (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then vk0 u d P vs (Nat.add acc 1)
    else if avD u d P m then vk0 u d P vs acc
    else none
def jk0 (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def yk0 (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match vk0 u c.1 c.2.2.2 rest 0 with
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
theorem xk0 {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    j0 u bank (RF f v) :=
  dq0 dom hP (by simpa only [av, avD] using h)
theorem hk0 {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), vk0 u d P l acc = some s0 →
      (∀ v ∈ l, j0 u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [vk0, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold vk0 at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := hk0 dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact xk0 dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := hk0 dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact xk0 dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem bk0 {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, j2]; exact Nat.add_le_add (rq0 dom v) ih
theorem gk0 {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    jk0 d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [jk0, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (rq0 dom a) _
theorem fk0 (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (d0 f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬v9 (d0 f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → j0 u bank (d0 f (observe (W T))) → c.2.1 ≤ p
theorem ck0 {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : yk0 u k rest a b (nb o a b) ka kb c = true) :
    g1 u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold yk0 at h
  cases hr0 : vk0 u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := hk0 dom hP rest 0 s0 hr0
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
        (sumc c.1 rest + cn c.1 (nb o a b)) + (jk0 c.1 ka a + jk0 c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = jk0 c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = jk0 c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ j0 u bank' (RF f (nb o a b)) ∧
        (∀ v, j0 u bank v → j0 u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (jk0 c.1 ka a + jk0 c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := qk0 o a b ho hr hP (xk0 dom hP ha') (xk0 dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, xk0 dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : j1 u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (d0 f)) := by
      rw [fk0]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), j0 u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact xk0 dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact xk0 dom r2 (hka rfl)
        · exact kb' v hv
    have bound := d4 f (x2 run _ nd rfl) nc r1 supp lo
    rw [fk0, j2] at bound
    have m1 := gk0 dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := gk0 dom kb b (rest.map (RF f))
    have m3 := bk0 dom rest
    have m4 := rq0 dom (nb o a b)
    omega
def pk0 (u : Bool) (Z : List d5) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, xq0 u (bq0 s.1 s.2.2.1) c.2)
theorem mk0 {u R T} {Z : List d5} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, d6 u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (pk0 u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (bq0 (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [fq0 dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := zk0 q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [pk0, Nat.zero_add] using b1, b2, lo⟩
theorem zNil {α : Type} {P : α → Prop} : ∀ s ∈ ([] : List α), P s := fun _ h => by cases h
theorem rk0 {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ s ∈ l, P s) :
    ∀ s ∈ a :: l, P s := fun s h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ ha) (hl s)
def dk0 (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (d9 vs 0 r) src then Nat.lor (d9 vs 0 r) (Nat.pow 2 dst) else d9 vs 0 r
theorem qz0 (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    dk0 vs src dst r < 64 := by
  have hq : d9 vs 0 r < 2 ^ 6 := kq0 vs 0 r (by decide) hv
  unfold dk0
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem kz0 (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (dk0 vs src dst r).testBit i = (d9 vs 0 r).testBit i := by
  unfold dk0
  split_ifs
  · rw [f0]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := qq0 dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem zz0 (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (dk0 vs src dst r).testBit dst = (d9 vs 0 r).testBit src := by
  have h0 : (d9 vs 0 r).testBit dst = false := by
    rw [zq0 vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold dk0
  rw [g6]
  cases hb : (d9 vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, f0]
    change ((d9 vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def vz0 (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  d7 vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := dk0 vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem jz0 {u R T E R' E' G d L vs src dst flip} (_hB : f6 T R E = true) (hB' : f6 G R' E' = true)
    (hL : LowN u R' G L) (h : vz0 u R T R' G d vs src dst flip = true) : d6 u R T (d, L, vs, flip) := by
  have b' := f8 hB'
  simp only [vz0, g6, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := d8 hnd
  let f : Row → Row := fun r => ⟨dk0 vs src dst r.val, qz0 vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ f5 R, j0 u ((f5 R').map observe) (d0 f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : d0 f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, c6 ⟨vs[j], hi6⟩ (f r), c6 ⟨j, hj6⟩ r]
        change (dk0 vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [kz0 vs src dst r.val vs[j] hneq]
        exact vq0 vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : d0 f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, c6 ⟨i, hi6⟩ (f r), c6 ⟨js, hjs6⟩ r]
        change (dk0 vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, zz0 vs src dst r.val hndst, ← hs_eq]
        exact vq0 vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, f5 R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
  · cases flip
    · have obs : d0 f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact g4 b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : d0 f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => g4 b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact j4 hc)
  · cases flip
    · have obs : d0 f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : d0 f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := j6 hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def yz0 (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (yz0 f a) = bit (f r) a := bit_table _ _
theorem xz0 (f : Row → Row) (d : Nat) (a b : Sig) : yz0 f (bin d a b) = bin d (yz0 f a) (yz0 f b) := by
  apply q5; intro r; simp only [bit_rename, bit_bin]
theorem bz0 (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (yz0 f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem gz0 (f : Row → Row) : yz0 f zero = zero ∧ yz0 f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem fz0 {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (yz0 f T) k (S.image (yz0 f)) := by
  have inj := bz0 f onto
  obtain ⟨fz, fo⟩ := gz0 f
  have pp (v) (p : proper v) : proper (yz0 f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : yz0 f (bin d a b) ∉ (insert a (insert b U)).image (yz0 f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, xz0] at fresh ih ⊢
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
def cz0 (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def pz0 (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), pz0 i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold pz0; decide +kernel
theorem mz0 (i : Nat) (hi : i < 5) (v : Nat) : W (cz0 i v) = yz0 (sig i) (W v) := by
  apply q5; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (cz0 i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold cz0; rw [f0, f0, s1, s2, g9, g9, g9]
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
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => cz0 i v) v
theorem rz0 : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (cz0 i a) = W (cz0 i b) := rz0 l hl' h
    rw [mz0 i hi a, mz0 i hi b] at e
    apply q5; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def dz0 (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem qv0 {u T k} (l : List Nat) (hT : dz0 T l = true) (s : List Nat)
    (h : g1 u (W T) k ((s.map (permN l)).map W).toFinset) : g1 u (W T) k (s.map W).toFinset := by
  simp only [dz0, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : g1 u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      g1 u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : g1 u (W (cz0 i T)) k ((s.map (cz0 i)).map W).toFinset := by
        apply ih hl' (cz0 i T) (s.map (cz0 i))
        have e1 : (s.map (cz0 i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (cz0 i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := fz0 run (sig i) onto
      rw [← mz0 i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (cz0 i)).map W).toFinset = (s.map W).toFinset.image (yz0 (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, mz0 i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def kv0 (_ : KwD) : KwM := (0, 0, 0, 0, 0, 0, 0, 0, false)
def kwOK (_ : Nat) (_ : KwD) : Bool := false
def zv0 (_ : List Nat) (_ : KwM) : Bool := false
theorem vv0 {T k : Nat} {l : List Nat} (_ : (l.map W).Nodup) (_ : l.length = k + 1)
    (_ : ∀ x ∈ l, x < 2 ^ 64) (q : KwD) (hT : kwOK T q = true) (_ : zv0 l (kv0 q) = true) :
    g1 false (W T) k (l.map W).toFinset := Bool.noConfusion hT
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem jv0 (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
theorem yv0 (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := jv0 (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem xv0 {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bv0 (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := yv0 b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem gv0 {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem fv0 {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [g9, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem cv0 {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← fv0 hv]
  rw [bv0, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem pv0 {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def mv0 (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mv0 N m) (Nat.pow 2 N))
theorem rv0 (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mv0 N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mv0, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := rv0 N m x hx
    change x * (1 + mv0 N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mv0 N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mv0 N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mv0 N m * x * 2 ^ N < 2 ^ N + mv0 N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mv0 N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mv0 N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mv0 N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem dv0 (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mv0 N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mv0 N (m + 1)) = 2 ^ N * Nat.mul x (mv0 N m) + x := by
      change x * (1 + mv0 N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mv0 N m)]
      rw [Nat.mul_comm (mv0 N m) x, Nat.mul_comm (x * mv0 N m) (2 ^ N)]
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
      exact dv0 N m x hx i' j (by omega) hj
def qj0 (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif g8 w m then blkM else 0) (Nat.mul (qj0 blkM pow2N w ms) pow2N)
theorem kj0 (N w : Nat) : ∀ P : List Nat,
    qj0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, qj0, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := kj0 N w ps
    simp only [List.map_cons, qj0, List.length_cons, Nat.succ_mul, f1]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change qj0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem zj0 (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (qj0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, qj0, f0, f1]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (qj0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (qj0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show qj0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          qj0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (qj0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show qj0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        qj0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact zj0 N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def vj0 (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif g8 w m then 1 else 0) (Nat.mul (vj0 w ms) 2)
theorem jj0 (w : Nat) : ∀ Q : List Nat, vj0 w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, vj0, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := jj0 w qs
    simp only [List.map_cons, vj0, List.length_cons, Nat.pow_succ, f1]
    change ((bif w.testBit q then 1 else 0) ||| (vj0 w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem yj0 (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (vj0 w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, vj0, f0, f1]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (vj0 w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (vj0 w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show vj0 w (qs.map (Nat.pow 2)) * 2 = vj0 w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
      change (vj0 w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show vj0 w (qs.map (Nat.pow 2)) * 2 = vj0 w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact yj0 w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem xj0 {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    g1 uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := pv0 hlt hne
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
  · obtain ⟨v, hv, hvp, hvq⟩ := h9 run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := h7 run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hj0 (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match m6 cuts i with
    | some c => yk0 u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match m6 kwms (Nat.sub i n0) with
      | some q => zv0 (p4 rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), m6 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := p4 rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def bj0 : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match bj0 ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def gj0 (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hj0 u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def fj0 (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match gj0 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match gj0 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match gj0 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  gj0 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def cj0 (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else fj0 true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else fj0 true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else fj0 true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else fj0 true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else fj0 false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else fj0 false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match cj0 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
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
  let uw := qj0 blkM pow2N w PM
  let vw := Nat.mul (vj0 w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (bj0 winfo) 0 hs
def pj0 (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => pj0 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev mj0 (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (dz0 T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def rj0 (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (dz0 T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem dj0 {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : rj0 T t = true) : mj0 u R T t := by
  simp only [rj0, g6, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem qy0 {u R T t k next o rest a b ja jb i} (ht : mj0 u R T t)
    (hn : ∀ s ∈ next, g1 u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ p4 rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hj0 u k t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map kv0)) t.perms (p9 next) rest a b (nb o a b) ja jb i = true) :
    g1 u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hj0 at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : m6 (p9 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ p4 rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (p8 hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [dz0, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← p5]
          apply qv0 l hsym
          have hsub : (((p4 rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((p4 rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, rz0 l hlt5 he⟩
            exact hgen _ (p7 nk)
          have hcard : (s.map W).toFinset.card ≤ (((p4 rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (m7 hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : m6 (p9 (t.kws.map kv0)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← p5]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (m7 hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (p4 rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [p6]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact vv0 (p7 nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : m6 (p9 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact ck0 (ht.1 q (m7 hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ky0 (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem zy0 (u : Bool) (P Q : List Nat) : ky0 u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem vy0 {u P Q m1 m2 l1 l2} (h1 : ky0 u P Q m1 l1) (h2 : ky0 u P Q m2 l2) :
    ky0 u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [f0, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem jy0 {u P Q x} (hx : WInv u P Q x) : ky0 u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem yy0 (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (vj0 w (Q.map (Nat.pow 2))) (mv0 Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, qj0 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (qj0 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (qj0 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := qj0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (vj0 w (Q.map (Nat.pow 2))) (mv0 N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := kj0 N w P
  have hvw : vw < 2 ^ (M * N) := rv0 N M (vj0 w (Q.map (Nat.pow 2))) (jj0 w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact gv0
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := zj0 N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [dv0 N M (vj0 w (Q.map (Nat.pow 2))) (jj0 w Q) i j hi hj, yj0 w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, cv0 hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, g9, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem xy0 (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    ky0 u P Q ((bj0 ws).headD 0) (ws.map Prod.fst)
  | [], _ => zy0 u P Q
  | x :: xs, hxs => by
    have ih := xy0 u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := jy0 (hxs x (List.mem_cons_self ..))
    unfold bj0
    cases hs : bj0 xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [f0, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact vy0 hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using vy0 hx ih
theorem hy0 {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ky0 u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem by0 {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ky0 u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ gv0
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [g9, cv0 hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem gy0 (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem fy0 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : mj0 u R T0 t) (hn : ∀ sx ∈ next, g1 u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ p4 (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : ky0 u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : gj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map kv0)) t.perms (p9 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    g1 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold gj0 at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hj0 u k t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map kv0)) t.perms (p9 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact qy0 ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact xj0 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem cy0 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : mj0 u R T0 t) (hn : ∀ sx ∈ next, g1 u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : ky0 u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : ky0 u t.mts t.xts kaM [a]) (hkb : ky0 u t.mts t.xts kbM [b])
    (hkz : ky0 u t.mts t.xts kz [nb o a b])
    (hchk : fj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map kv0)) t.perms (p9 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    g1 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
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
    have n1 := y9 jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, y9 ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ p4 (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold fj0 at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := p9 t.cuts
  set kwms := p9 (t.kws.map kv0)
  set nx := p9 next
  set m0 := Nat.lor kRest kz
  cases h1 : gj0 u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : gj0 u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : gj0 u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact fy0 ht hn opk nk sub rlen_eq hfit (vy0 hkR hkz) (gy0 (prefWs ++ bsWs) a b z false false) hchk
        · exact fy0 ht hn opk nk sub rlen_eq hfit (by have h := vy0 (vy0 hkR hkz) hkb; rwa [List.append_assoc] at h) (gy0 (prefWs ++ bsWs) a b z false true) h3
        · exact fy0 ht hn opk nk sub rlen_eq hfit (by have h := vy0 (vy0 hkR hkz) hka; rwa [List.append_assoc] at h) (gy0 (prefWs ++ bsWs) a b z true false) h2
        · exact fy0 ht hn opk nk sub rlen_eq hfit (by have h := vy0 (vy0 hkR hkz) (vy0 hka hkb); rwa [List.append_assoc] at h) (gy0 (prefWs ++ bsWs) a b z true true) h1
theorem py0 {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : mj0 u R T t) (hn : ∀ sx ∈ next, g1 u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : ky0 u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : cj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map kv0)) t.perms (p9 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    g1 u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    cy0 ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (jy0 ha) (jy0 hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold cj0 at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else fj0 false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map kv0)) t.perms (p9 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := r8 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := hy0 (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [g9, g9, f0, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [g9, g9]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := r8 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := hy0 (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [g9, f0, g9, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [f0, f0]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else fj0 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map kv0)) t.perms (p9 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else fj0 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map kv0)) t.perms (p9 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else fj0 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map kv0)) t.perms (p9 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := r8 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := by0 (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [g9, g9]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := r8 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := by0 (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [f0, f0]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := r8 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := by0 (u := true) (z := nb 2 a b) (@xv0 ua ub _ ha.1) (@xv0 va vb _ ha.2.1) (fun i j hi hj => by
              rw [bv0, bv0, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, g9, tb_xor, g9]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := r8 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := by0 (u := true) (z := nb 3 a b) (@xv0 ub ua _ hb.1) (@xv0 vb va _ hb.2.1) (fun i j hi hj => by
              rw [bv0, bv0, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, g9, tb_xor, g9]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem my0 {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ky0 u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (bj0 ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      ky0 u P Q kRest (pW ++ bW) ∧
      cj0 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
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
      have hsuf := xy0 u P Q tl htl
      unfold goBK at hgo
      cases hst : bj0 tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), bj0 l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold bj0; cases bj0 tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : bj0 (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold bj0; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ky0 u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := vy0 hkP hsf_cov
        cases hpk_eq : cj0 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : ky0 u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := vy0 (jy0 hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (bj0 tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem ry0 {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ky0 u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (bj0 ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ky0 u P Q kRest (pW ++ bW) ∧
        cj0 u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ky0 u P Q kRest (pW ++ bW) ∧
        cj0 u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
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
      cases hst : bj0 tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), bj0 l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold bj0; cases bj0 tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : bj0 (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold bj0; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (bj0 tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := my0 tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := my0 tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : ky0 u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := vy0 (jy0 hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (bj0 tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem dy0 {u R T E t k next s hs hs_out} (hB : f6 T R E = true) (ht : mj0 u R T t)
    (hn : ∀ sx ∈ next, g1 u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mv0 t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (p9 t.cuts) (p9 (t.kws.map kv0)) t.perms (p9 next) s hs = some hs_out) :
    g1 u (W T) (k + 1) (s.map W).toFinset := by
  have b := f8 hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := m9 ha
    have lt := (m8 ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := f4 (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mv0 t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact yy0 u t.mts t.xts (lt w hw)
    apply c9 ndW hTm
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map kv0)) t.perms (p9 next)
        s [] winfo s (bj0 winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := ry0 winfo s [] 0 hs hs_out hfst.symm hwinfo (zy0 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ky0 u t.mts t.xts kRest (pW ++ bW) →
        cj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map kv0)) t.perms (p9 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        g1 u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact py0 ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold c7 at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (c7 (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold c7 kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold c7 at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := q2 hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (q1 hd _ _).symm) fits
      have e : (c7 (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (q0 d) c a) kb ka).toFinset := by
        unfold c7 kidW; rw [W_nb, q1 hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem qx0 {u R T E t k next} (hB : f6 T R E = true) (ht : mj0 u R T t)
    (hn : ∀ sx ∈ next, g1 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    pj0 u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mv0 t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (p9 t.cuts) (p9 (t.kws.map kv0)) t.perms (p9 next) Ws hs = true →
    r5 u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold pj0 at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mv0 t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (p9 t.cuts) (p9 (t.kws.map kv0)) t.perms (p9 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact dy0 hB ht hn h1
      · exact qx0 hB ht hn ss hs' hl st hst
def kx0 (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mv0 t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def zx0 (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  f6 T R E = true ∧ mj0 u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mv0 t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = p9 t.cuts ∧ kwms = p9 (t.kws.map kv0)
theorem vx0 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : f6 T R E = true) (ht : mj0 u R T t)
    (hc : kx0 t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    zx0 u R T E t n0 n1 blkM M N pow2N repM allM PM QM (p9 t.cuts) (p9 (t.kws.map kv0)) := by
  simp only [kx0, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem jx0 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : f6 T R E = true)
    (hc : ∀ c ∈ t.cuts, CutP u R T c)
    (h : (rj0 T t && kx0 t n0 n1 blkM M N pow2N repM allM PM QM) = true) :
    zx0 u R T E t n0 n1 blkM M N pow2N repM allM PM QM (p9 t.cuts) (p9 (t.kws.map kv0)) := by
  rw [Bool.and_eq_true] at h
  exact vx0 hB (dj0 hc h.1) h.2
theorem yx0 {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : zx0 u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : r5 u T k next) (hnl : nl = next.length) (hnx : nx = p9 next)
    (h : pj0 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    r5 u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact qx0 hB ht hI Wpart hs h
def xx0 (cs : List (List Nat)) (i : Nat) : Nat :=
  match m6 cs i with | some v => v | none => 0
def hx0 : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: hx0 ws
def bx0 (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => bx0 v n (v :: acc)
def gx0 (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := xx0 pal b
      gx0 pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := xx0 pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        gx0 pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            gx0 pal prev n rest2 (bx0 prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else gx0 pal prev n rest (bx0 prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := xx0 pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            gx0 pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            gx0 pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            gx0 pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            gx0 pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def fx0 (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  gx0 pal 0 tokens (hx0 ws) []
theorem cx0 : full < 2 ^ 64 := by decide
theorem full_tb (r : Row) : full.testBit r.val = true := by
  have := r.isLt; revert r; decide +kernel
theorem px0 (a : Nat) : W (Nat.xor a full) = neg (W a) := by
  apply q5; intro r; rw [bit_neg, bit_W, bit_W, tb_xor, full_tb r]
  cases a.testBit r.val <;> rfl
def mx0 (prev : Nat → Finset Sig → Prop) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => (S = {target} ∧ proper target) ∨
      ∃ (U : Finset Sig) (a : Sig), S = insert a U ∧ proper a ∧ neg a ∉ S ∧ prev 0 (insert (neg a) U)
  | k + 1, S => (S = {target} ∧ proper target) ∨
      (∃ (U : Finset Sig) (a : Sig), S = insert a U ∧ proper a ∧ neg a ∉ S ∧ prev (k + 1) (insert (neg a) U)) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ S = insert a (insert b U) ∧
        proper a ∧ proper b ∧ a ≠ b ∧ bin d a b ∉ S ∧ mx0 prev target k (insert (bin d a b) U))
def rx0 : Nat → Sig → Nat → Finset Sig → Prop
  | 0, target, k, S => ∃ k', k' ≤ k ∧ Live false target k' S
  | r + 1, target, k, S => mx0 (rx0 r target) target k S
def dx0 (r : Nat) (T : Sig) (k : Nat) (S : Finset Sig) : Prop := ¬rx0 r T k S
def qh0 (r T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, dx0 r (W T) k (s.map W).toFinset
theorem kh0 (r T k) : qh0 r T k [] := fun _ h => by cases h
theorem zh0 {r T k D1 D2} (h1 : qh0 r T k D1) (h2 : qh0 r T k D2) : qh0 r T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma vh0 {p1 p2 : Nat → Finset Sig → Prop} {target : Sig}
    (hp : ∀ k S, p1 k S → p2 k S) : ∀ {k S}, mx0 p1 target k S → mx0 p2 target k S
  | 0, S, h => by
    rcases h with h | ⟨U, a, rfl, ha, hf, hn⟩
    · exact Or.inl h
    · exact Or.inr ⟨U, a, rfl, ha, hf, hp _ _ hn⟩
  | k + 1, S, h => by
    rcases h with h | ⟨U, a, rfl, ha, hf, hn⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, ht⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, rfl, ha, hf, hp _ _ hn⟩)
    · exact Or.inr (Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, vh0 hp ht⟩)
private lemma jh0 {prev : Nat → Finset Sig → Prop} {target : Sig}
    (hp : ∀ k S, prev k S → ∀ v ∈ S, proper v) : ∀ {k S}, mx0 prev target k S → ∀ v ∈ S, proper v
  | 0, S, h, v, hv => by
    rcases h with ⟨rfl, ht⟩ | ⟨U, a, rfl, ha, _, hn⟩
    · exact (Finset.mem_singleton.mp hv).symm ▸ ht
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ha
      · exact hp _ _ hn v (Finset.mem_insert_of_mem hv)
  | k + 1, S, h, v, hv => by
    rcases h with ⟨rfl, ht⟩ | ⟨U, a, rfl, ha, _, hn⟩ | ⟨U, a, b, d, _, rfl, ha, hb, _, _, ht⟩
    · exact (Finset.mem_singleton.mp hv).symm ▸ ht
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ha
      · exact hp _ _ hn v (Finset.mem_insert_of_mem hv)
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ha
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hb
        · exact jh0 hp ht v (Finset.mem_insert_of_mem hv)
theorem yh0 {r target k S} (h : rx0 r target k S) : ∀ v ∈ S, proper v := by
  induction r generalizing k S with
  | zero => obtain ⟨_, _, hl⟩ := h; exact q3 hl
  | succ r ih => exact jh0 (fun _ _ hr => ih hr) h
private lemma xh0 {prev : Nat → Finset Sig → Prop} {target : Sig}
    (hs : ∀ k S, prev k S → S.card ≤ k + 1) : ∀ {k S}, mx0 prev target k S → S.card ≤ k + 1
  | 0, S, h => by
    rcases h with ⟨rfl, _⟩ | ⟨U, a, rfl, _, hf, hn⟩
    · simp only [Finset.card_singleton, Nat.le_refl]
    · have hu := hs 0 _ hn
      have hna : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
      rw [Finset.card_insert_of_notMem hna] at hu
      have hle := Finset.card_insert_le a U
      omega
  | k + 1, S, h => by
    rcases h with ⟨rfl, _⟩ | ⟨U, a, rfl, _, hf, hn⟩ | ⟨U, a, b, d, _, rfl, _, _, _, hf, ht⟩
    · simp only [Finset.card_singleton]; omega
    · have hu := hs (k + 1) _ hn
      have hna : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
      rw [Finset.card_insert_of_notMem hna] at hu
      have hle := Finset.card_insert_le a U
      omega
    · have ih := xh0 hs ht
      have hnb : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      rw [Finset.card_insert_of_notMem hnb] at ih
      have h1 := Finset.card_insert_le a (insert b U)
      have h2 := Finset.card_insert_le b U
      omega
theorem hh0 {r target k S} (h : rx0 r target k S) : S.card ≤ k + 1 := by
  induction r generalizing k S with
  | zero => obtain ⟨k', hk, hl⟩ := h; have := q4 hl; omega
  | succ r ih => exact xh0 (fun _ _ hr => ih hr) h
private lemma bh0 {prev : Nat → Finset Sig → Prop} {target : Sig}
    (hm : ∀ k S, prev k S → prev (k + 1) S) : ∀ {k S}, mx0 prev target k S → mx0 prev target (k + 1) S
  | 0, S, h => by
    rcases h with ⟨rfl, ht⟩ | ⟨U, a, rfl, ha, hf, hn⟩
    · exact Or.inl ⟨rfl, ht⟩
    · exact Or.inr (Or.inl ⟨U, a, rfl, ha, hf, hm 0 _ hn⟩)
  | k + 1, S, h => by
    rcases h with ⟨rfl, ht⟩ | ⟨U, a, rfl, ha, hf, hn⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, ht⟩
    · exact Or.inl ⟨rfl, ht⟩
    · exact Or.inr (Or.inl ⟨U, a, rfl, ha, hf, hm (k + 1) _ hn⟩)
    · exact Or.inr (Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, bh0 hm ht⟩)
theorem gh0 {r target k S} (h : rx0 r target k S) : rx0 r target (k + 1) S := by
  induction r generalizing k S with
  | zero => obtain ⟨k', hk, hl⟩ := h; exact ⟨k', by omega, hl⟩
  | succ r ih => exact bh0 (fun _ _ hr => ih hr) h
private lemma fh0 {target k' k S} (hk : k' ≤ k) (hl : Live false target k' S) : rx0 1 target k S := by
  induction k' generalizing k S with
  | zero =>
    obtain ⟨rfl, hp⟩ := hl
    cases k with
    | zero => exact Or.inl ⟨rfl, hp⟩
    | succ k => exact Or.inl ⟨rfl, hp⟩
  | succ k' ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := hl
      have hd2 : d < 2 := by rcases hd with h | ⟨h, _⟩; exact h; exact Bool.noConfusion h
      exact Or.inr (Or.inr ⟨U, a, b, d, hd2, rfl, ha, hb, hab, hf, ih (by omega) tail⟩)
theorem ch0 {r target k S} (h : rx0 r target k S) : rx0 (r + 1) target k S := by
  induction r generalizing k S with
  | zero => obtain ⟨k', hk, hl⟩ := h; exact fh0 hk hl
  | succ r ih => exact vh0 (fun _ _ hr => ih hr) h
theorem ph0 {r T k S} (h : rx0 r T k S) {p q : Row} (diff : bit p T ≠ bit q T) :
    ∃ a ∈ S, bit p a ≠ bit q a := by
  induction r generalizing k S with
  | zero => obtain ⟨_, _, hl⟩ := h; exact h7 hl diff
  | succ r ih =>
    induction k generalizing S with
    | zero =>
      rcases h with ⟨rfl, _⟩ | ⟨U, a, rfl, _, _, hn⟩
      · exact ⟨_, Finset.mem_singleton_self _, diff⟩
      · obtain ⟨v, hv, hd⟩ := ih hn
        rcases Finset.mem_insert.mp hv with rfl | hv
        · refine ⟨a, Finset.mem_insert_self .., fun eq => hd ?_⟩
          rw [bit_neg, bit_neg, eq]
        · exact ⟨v, Finset.mem_insert_of_mem hv, hd⟩
    | succ k ihk =>
      rcases h with ⟨rfl, _⟩ | ⟨U, a, rfl, _, _, hn⟩ | ⟨U, a, b, d, _, rfl, _, _, _, _, ht⟩
      · exact ⟨_, Finset.mem_singleton_self _, diff⟩
      · obtain ⟨v, hv, hd⟩ := ih hn
        rcases Finset.mem_insert.mp hv with rfl | hv
        · refine ⟨a, Finset.mem_insert_self .., fun eq => hd ?_⟩
          rw [bit_neg, bit_neg, eq]
        · exact ⟨v, Finset.mem_insert_of_mem hv, hd⟩
      · obtain ⟨v, hv, hd⟩ := ihk ht
        rcases Finset.mem_insert.mp hv with rfl | hv
        · by_cases aeq : bit p a = bit q a
          · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), fun beq => hd ?_⟩
            rw [bit_bin, bit_bin, aeq, beq]
          · exact ⟨a, Finset.mem_insert_self .., aeq⟩
        · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hd⟩
theorem mh0 {r T k S} (h : rx0 r T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (p q : Row) (diff : bit p T ≠ bit q T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit p v = bit q v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := ph0 h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
private lemma rh0 {r target k U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (h : rx0 r target k (insert (bin d a b) U)) :
    rx0 r target (k + 1) (insert a (insert b U)) := by
  cases r with
  | zero =>
    obtain ⟨k', hk, hl⟩ := h
    exact ⟨k' + 1, by omega, Live.binary (Or.inl hd) ha hb hab hf hl⟩
  | succ r =>
    exact Or.inr (Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, h⟩)
private lemma dh0 {r k target} {w : List Sig} {z : Sig} {S} (h : rx0 r target k S)
    (hz : k7 w z ∨ z4 false w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ S', rx0 r target (k + 1) S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨S, gh0 h, ?_⟩
      intro a ha
      rcases (List.mem_append.mp (sub a ha)).imp id List.mem_singleton.mp with ha' | rfl
      · exact ha'
      · exact hw
    · have hp := yh0 h z hm
      rcases hz with hr | ⟨d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        rcases hd with hd2 | ⟨hf, _⟩
        · let U := S.erase (bin d a b)
          have ht : rx0 r target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
          have hu : ∀ v ∈ U, v ∈ w := by
            intro v hv
            obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp hv
            exact (List.mem_append.mp (sub v hm')).resolve_right (fun h => hne (List.mem_singleton.mp h))
          have hf' : bin d a b ∉ insert a (insert b U) := by
            intro hh
            rcases Finset.mem_insert.mp hh with eq | hh
            · exact hw (eq.symm ▸ ha)
            rcases Finset.mem_insert.mp hh with eq | hh
            · exact hw (eq.symm ▸ hb)
            · exact hw (hu _ hh)
          exact ⟨insert a (insert b U), rh0 hd2 pa pb hab hf' ht, fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact ha
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hb
            · exact hu v hv⟩
        · exact Bool.noConfusion hf
  · refine ⟨S, gh0 h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma qb0 {r k target} {w : List Sig} {g : Gate} {S} (h : rx0 r target k S)
    (hg : g.op = GateOp.not) (sub : ∀ a ∈ S, a ∈ w ++ [gv w g]) :
    ∃ S', rx0 (r + 1) target k S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : gv w g ∈ S
  · by_cases hw : gv w g ∈ w
    · refine ⟨S, ch0 h, ?_⟩
      intro a ha
      rcases (List.mem_append.mp (sub a ha)).imp id List.mem_singleton.mp with ha' | e
      · exact ha'
      · exact e.symm ▸ hw
    · have hp := yh0 h _ hm
      cases hin : g.inputs with
      | nil =>
        have hgv : gv w g = one := by simp only [gv, hin, hg, List.map_nil, List.headD_nil]; exact k9.1
        exact False.elim (hp.2 hgv)
      | cons i rest =>
        have hgv : gv w g = neg (w.getD i zero) := by simp only [gv, hin, hg, List.map_cons, List.headD_cons]
        set a := w.getD i zero
        have ha : proper a := k3 (hgv ▸ hp)
        have haw : a ∈ w := by
          cases hw_i : w[i]? with
          | none => exact False.elim (ha.1 (by simp only [a, List.getD_eq_getElem?_getD, hw_i, Option.getD_none]))
          | some x =>
            have hax : a = x := by simp only [a, List.getD_eq_getElem?_getD, hw_i, Option.getD_some]
            rw [hax]; exact List.mem_of_getElem? hw_i
        let U := S.erase (neg a)
        have hm' : neg a ∈ S := hgv ▸ hm
        have hS : rx0 r target k (insert (neg a) U) := (Finset.insert_erase hm').symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm''⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm'')).resolve_right (fun h => hne (hgv ▸ List.mem_singleton.mp h))
        have hfresh : neg a ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | hu'
          · exact hw (hgv.symm ▸ eq.symm ▸ haw)
          · exact Finset.notMem_erase (neg a) S hu'
        have step : rx0 (r + 1) target k (insert a U) := by
          cases k with
          | zero => exact Or.inr ⟨U, a, rfl, ha, hfresh, hS⟩
          | succ k => exact Or.inr (Or.inl ⟨U, a, rfl, ha, hfresh, hS⟩)
        exact ⟨insert a U, step, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact haw; exact hu v hv⟩
  · refine ⟨S, ch0 h, ?_⟩
    intro a ha
    have hn : a ≠ gv w g := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
theorem kb0 {r k target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hr : gs.countP isNot ≤ r) (hk : gs.countP (fun g => !isNot g) ≤ k)
    (hp : proper target) (hout : target ∈ execute gs w) :
    ∃ S, rx0 r target k S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing r k w with
  | nil =>
    refine ⟨{target}, ?_, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
    cases r with
    | zero => exact ⟨0, Nat.zero_le _, Live.stop hp⟩
    | succ r => cases k with | zero => exact Or.inl ⟨rfl, hp⟩ | succ k => exact Or.inl ⟨rfl, hp⟩
  | cons g gs ih =>
    rw [List.countP_cons] at hr hk
    have lg_g := legal g (List.mem_cons_self ..)
    have lg_gs : ∀ q ∈ gs, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (List.mem_cons_of_mem _ hq)
    cases hnot : isNot g
    · simp only [hnot, Bool.false_eq_true, Bool.not_false, ite_true, ite_false] at hr hk
      cases k with
      | zero => omega
      | succ k =>
        have hk' : gs.countP (fun g => !isNot g) ≤ k := by omega
        obtain ⟨S, hS, hsub⟩ := ih (r := r) (k := k) (w ++ [gv w g]) lg_gs hr hk' hout
        have rep := v3 false w g lg_g (fun _ => hnot)
        have hmap : w.map (nrm false) = w := (List.map_congr_left fun _ _ => q6 _).trans (List.map_id w)
        unfold Repr at rep
        simp only [hmap, q6] at rep
        have rep' : k7 w (gv w g) ∨ z4 false w (gv w g) :=
          rep.imp id (fun hh => hh.2)
        exact dh0 hS rep' hsub
    · simp only [hnot, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at hr hk
      cases r with
      | zero => omega
      | succ r =>
        have hr' : gs.countP isNot ≤ r := by omega
        obtain ⟨S, hS, hsub⟩ := ih (r := r) (k := k) (w ++ [gv w g]) lg_gs hr' hk hout
        have hgop : g.op = GateOp.not := by
          cases hgo : g.op <;> simp only [isNot, hgo] at hnot <;> first | exact False.elim (Bool.false_ne_true hnot) | rfl
        exact qb0 hS hgop hsub
def zb0 (rest : List Nat) (a z : Nat) (ka : Bool) : List Nat :=
  z :: (bif ka then a :: rest else rest)
def vb0 (rest : List Nat) (a z : Nat) (ka : Bool) : List Sig :=
  W z :: kept ka (W a) (rest.map W)
theorem jb0 (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((zb0 rest a z ka).map W).toFinset = (vb0 rest a z ka).toFinset := by
  ext v; cases ka <;> simp only [zb0, vb0, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem yb0 (rest : List Nat) (a z : Nat) (ka : Bool) :
    (zb0 rest a z ka).length = (vb0 rest a z ka).length := by
  cases ka <;> simp only [zb0, vb0, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidNotRaw {rest : List Nat} {a z x : Nat} {ka : Bool} (hx : x ∈ zb0 rest a z ka) :
    x = z ∨ (ka = true ∧ x = a) ∨ x ∈ rest := by
  cases ka <;> simp only [zb0, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr h))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr h)))
theorem xb0 {rest : List Nat} {a z : Nat} {ka : Bool} (nk : (vb0 rest a z ka).Nodup) :
    ((zb0 rest a z ka).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((zb0 rest a z ka).map W).toFinset.card = (vb0 rest a z ka).length := by
    rw [jb0, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, yb0]
abbrev bb0 := Nat × Nat × Nat × Nat × List Nat × List Nat
def gb0 (T : Nat) (MTs XTs : List Nat) (bp : bb0) : Bool :=
  MTs.all (fun p => Nat.blt p 64 && tbF T p) &&
  XTs.all (fun q => Nat.blt q 64 && !(tbF T q)) &&
  Nat.beq bp.1 (Nat.sub (Nat.pow 2 XTs.length) 1) &&
  Nat.beq bp.2.1 (Nat.pow 2 XTs.length) &&
  Nat.beq bp.2.2.1 (mv0 XTs.length MTs.length) &&
  Nat.beq bp.2.2.2.1 (Nat.sub (Nat.pow 2 (Nat.mul MTs.length XTs.length)) 1) &&
  (bp.2.2.2.2.1 == MTs.map (Nat.pow 2)) &&
  (bp.2.2.2.2.2 == XTs.map (Nat.pow 2))
def fb0 (T : Nat) (MTs XTs : List Nat) (bp : bb0) : Prop :=
  MTs.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  XTs.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true ∧
  bp.1 = Nat.sub (Nat.pow 2 XTs.length) 1 ∧
  bp.2.1 = Nat.pow 2 XTs.length ∧
  bp.2.2.1 = mv0 XTs.length MTs.length ∧
  bp.2.2.2.1 = Nat.sub (Nat.pow 2 (Nat.mul MTs.length XTs.length)) 1 ∧
  bp.2.2.2.2.1 = MTs.map (Nat.pow 2) ∧
  bp.2.2.2.2.2 = XTs.map (Nat.pow 2)
theorem cb0 {T MTs XTs bp} (h : gb0 T MTs XTs bp = true) : fb0 T MTs XTs bp := by
  simp only [gb0, g6, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hM, hX⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨hM, hX, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, h5, h6⟩
def pb0 (u : Bool) (bp : bb0) : List Nat → Nat
  | [] => 0
  | w :: ws => Nat.lor (mkWI u bp.1 bp.2.1 bp.2.2.1 bp.2.2.2.1 bp.2.2.2.2.1 bp.2.2.2.2.2 w).2.2.2 (pb0 u bp ws)
def mb0 (u : Bool) (bp : bb0) (l : List Nat) : Bool :=
  !(Nat.beq (pb0 u bp l) bp.2.2.2.1)
theorem rb0 {u : Bool} {P Q : List Nat} {bp : bb0}
    (e1 : bp.1 = Nat.sub (Nat.pow 2 Q.length) 1)
    (e2 : bp.2.1 = Nat.pow 2 Q.length)
    (e3 : bp.2.2.1 = mv0 Q.length P.length)
    (e4 : bp.2.2.2.1 = Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1)
    (e5 : bp.2.2.2.2.1 = P.map (Nat.pow 2))
    (e6 : bp.2.2.2.2.2 = Q.map (Nat.pow 2)) :
    ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) → ky0 u P Q (pb0 u bp l) l
  | [], _ => zy0 u P Q
  | w :: ws, hlt => by
    have hw : WInv u P Q (mkWI u bp.1 bp.2.1 bp.2.2.1 bp.2.2.2.1 bp.2.2.2.2.1 bp.2.2.2.2.2 w) := by
      unfold mkWI; dsimp only; rw [e1, e2, e3, e4, e5, e6]
      exact yy0 u P Q (hlt w (List.mem_cons_self ..))
    have ih := rb0 (u := u) e1 e2 e3 e4 e5 e6 ws (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
    exact vy0 (jy0 hw) ih
theorem db0 {u : Bool} {r T k : Nat} {MTs XTs : List Nat} {bp : bb0} {l : List Nat}
    (hSep : fb0 T MTs XTs bp) (hr : u = false → r = 0) (hlt : ∀ x ∈ l, x < 2 ^ 64)
    (hk : mb0 u bp l = true) : dx0 r (W T) k (l.map W).toFinset := by
  obtain ⟨hM, hX, e1, e2, e3, e4, e5, e6⟩ := hSep
  unfold mb0 at hk
  rw [Bool.not_eq_true', e4] at hk
  have hmc := rb0 (u := u) e1 e2 e3 e4 e5 e6 l hlt
  have hall : Nat.sub (Nat.pow 2 (Nat.mul MTs.length XTs.length)) 1 = 2 ^ (MTs.length * XTs.length) - 1 := rfl
  rw [hall] at hk
  obtain ⟨idx, hidx, htb⟩ := pv0 hmc.1 hk
  have hQpos : 0 < XTs.length := by
    by_contra hq0
    have he0 : XTs.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / XTs.length
  let j := idx % XTs.length
  have hi : i < MTs.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < XTs.length := Nat.mod_lt idx hQpos
  have eidx : i * XTs.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx XTs.length
  have hpi := List.all_eq_true.mp hM MTs[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hX XTs[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if u = true then w.testBit MTs[i] = w.testBit XTs[j] else (!(w.testBit MTs[i]) || w.testBit XTs[j]) = true :=
    fun w hw => hmc.2 i j hi hj w hw (eidx.symm ▸ htb)
  intro run
  cases hu : u
  · have hr0 := hr hu
    subst hr0
    obtain ⟨k', _, hl⟩ := run
    obtain ⟨v, hv, hvp, hvq⟩ := h9 hl rfl (r := ⟨MTs[i], hpi.1⟩) (s := ⟨XTs[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hu, Bool.false_eq_true, ite_false, hvp, hvq, Bool.not_true, Bool.false_or] at hwx
  · obtain ⟨v, hv, hne'⟩ := ph0 run (p := ⟨MTs[i], hpi.1⟩) (q := ⟨XTs[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'
    rw [bit_W, bit_W]
    have hwx := hw0 x hx
    simp only [hu, ite_true] at hwx
    exact hwx
theorem qg0 (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow, decide_eq_true rfl]
theorem kg0 {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h)]
theorem zg0 {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    cases h : Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p)
    · rfl
    · have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
      rw [g9, hwp, Bool.false_and, qg0] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    cases h : Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p)
    · rfl
    · have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
      rw [g9, hwp, Bool.false_and, qg0] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [g9, f0]
      by_cases hip : i = p
      · subst hip; rw [hwp, qg0]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, kg0 hip]; rfl
        · rw [kg0 hip, kg0 hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    cases h : Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p)
    · rfl
    · have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
      rw [g9, f0, hwq, qg0, Bool.or_true, Bool.true_and, kg0 hpq.symm] at e
      exact Bool.noConfusion e
abbrev Ch4D := Nat × Nat × Nat × Nat
abbrev Ch4M := Nat × Nat × Nat × Nat × Nat × Nat
def vg0 (T : Nat) (c : Ch4D) : Bool :=
  Nat.blt c.1 64 && Nat.blt c.2.1 64 && Nat.blt c.2.2.1 64 && Nat.blt c.2.2.2 64 &&
  tbF T c.1 && !(tbF T c.2.1) && tbF T c.2.2.1 && !(tbF T c.2.2.2)
def jg0 (c : Ch4D) : Ch4M :=
  let m0 := Nat.pow 2 c.1
  let m1 := Nat.pow 2 c.2.1
  let m2 := Nat.pow 2 c.2.2.1
  let m3 := Nat.pow 2 c.2.2.2
  (Nat.lor m0 m1, m0, Nat.lor m1 m2, m1, Nat.lor m2 m3, m2)
def yg0 (l : List Nat) (m : Ch4M) : Bool :=
  l.all fun w =>
    !(Nat.beq (Nat.land w m.1) m.2.1) &&
    !(Nat.beq (Nat.land w m.2.2.1) m.2.2.2.1) &&
    !(Nat.beq (Nat.land w m.2.2.2.2.1) m.2.2.2.2.2)
private lemma xg0 {d : Nat} (hd : d < 2) {a b : Sig} {p q : Row}
    (ha : bit p a = true → bit q a = true) (hb : bit p b = true → bit q b = true) :
    bit p (bin d a b) = true → bit q (bin d a b) = true := by
  intro hp
  rw [bit_bin] at hp ⊢
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · simp only [ite_true, Bool.and_eq_true] at hp ⊢; exact ⟨ha hp.1, hb hp.2⟩
  · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hp ⊢
    exact hp.imp ha hb
theorem hg0 {T k : Nat} {l : List Nat} (c : Ch4D)
    (hc : vg0 T c = true) (hk : yg0 l (jg0 c) = true) :
    dx0 1 (W T) k (l.map W).toFinset := by
  simp only [vg0, g6, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hc
  have hne01 : c.1 ≠ c.2.1 := fun e => by rw [e, ht1] at ht0; exact Bool.noConfusion ht0
  have hne12 : c.2.1 ≠ c.2.2.1 := fun e => by rw [e, ht2] at ht1; exact Bool.noConfusion ht1
  have hne23 : c.2.2.1 ≠ c.2.2.2 := fun e => by rw [e, ht3] at ht2; exact Bool.noConfusion ht2
  let r0 : Row := ⟨c.1, hp0⟩
  let r1 : Row := ⟨c.2.1, hp1⟩
  let r2 : Row := ⟨c.2.2.1, hp2⟩
  let r3 : Row := ⟨c.2.2.2, hp3⟩
  have hS : ∀ v ∈ (l.map W).toFinset, (bit r0 v = true → bit r1 v = true) ∧
      (bit r1 v = true → bit r2 v = true) ∧ (bit r2 v = true → bit r3 v = true) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hkw := List.all_eq_true.mp hk w hw
    dsimp only [jg0] at hkw
    simp only [Bool.and_eq_true, Bool.not_eq_true', zg0 hne01, zg0 hne12, zg0 hne23] at hkw
    obtain ⟨⟨k01, k12⟩, k23⟩ := hkw
    rw [bit_W, bit_W, bit_W, bit_W]
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
    · cases hb1 : w.testBit c.2.1; rw [h0, hb1] at k01; exact Bool.noConfusion k01; rfl
    · cases hb2 : w.testBit c.2.2.1; rw [h1, hb2] at k12; exact Bool.noConfusion k12; rfl
    · cases hb3 : w.testBit c.2.2.2; rw [h2, hb3] at k23; exact Bool.noConfusion k23; rfl
  have core : ∀ k' S, mx0 (rx0 0 (W T)) (W T) k' S →
      (∀ v ∈ S, (bit r0 v = true → bit r1 v = true) ∧ (bit r1 v = true → bit r2 v = true) ∧ (bit r2 v = true → bit r3 v = true)) → False := by
    intro k'
    induction k' with
    | zero =>
      intro S h hprop
      rcases h with ⟨rfl, _⟩ | ⟨U, a, rfl, _, _, hn⟩
      · have := (hprop (W T) (Finset.mem_singleton_self _)).1 ((bit_W r0 T).trans ht0)
        rw [bit_W] at this; rw [ht1] at this; exact Bool.noConfusion this
      · obtain ⟨_, _, hl⟩ := hn
        cases hr1 : bit r1 (neg a)
        · obtain ⟨v, hv, vp, vq⟩ := h9 hl rfl (r := r2) (s := r3) ((bit_W r2 T).trans ht2) ((bit_W r3 T).trans ht3)
          rcases Finset.mem_insert.mp hv with rfl | hvu
          · have ha1 : bit r1 a = true := by rw [bit_neg] at hr1; cases hq : bit r1 a; rw [hq] at hr1; exact Bool.noConfusion hr1; rfl
            have ha2 : bit r2 a = true := (hprop a (Finset.mem_insert_self ..)).2.1 ha1
            rw [bit_neg, ha2] at vp; exact Bool.noConfusion vp
          · have := (hprop v (Finset.mem_insert_of_mem hvu)).2.2 vp; rw [this] at vq; exact Bool.noConfusion vq
        · obtain ⟨v, hv, vp, vq⟩ := h9 hl rfl (r := r0) (s := r1) ((bit_W r0 T).trans ht0) ((bit_W r1 T).trans ht1)
          rcases Finset.mem_insert.mp hv with rfl | hvu
          · rw [hr1] at vq; exact Bool.noConfusion vq
          · have := (hprop v (Finset.mem_insert_of_mem hvu)).1 vp; rw [this] at vq; exact Bool.noConfusion vq
    | succ k' ih =>
      intro S h hprop
      rcases h with ⟨rfl, _⟩ | ⟨U, a, rfl, _, _, hn⟩ | ⟨U, a, b, d, hd, rfl, _, _, _, _, ht⟩
      · have := (hprop (W T) (Finset.mem_singleton_self _)).1 ((bit_W r0 T).trans ht0)
        rw [bit_W] at this; rw [ht1] at this; exact Bool.noConfusion this
      · obtain ⟨_, _, hl⟩ := hn
        cases hr1 : bit r1 (neg a)
        · obtain ⟨v, hv, vp, vq⟩ := h9 hl rfl (r := r2) (s := r3) ((bit_W r2 T).trans ht2) ((bit_W r3 T).trans ht3)
          rcases Finset.mem_insert.mp hv with rfl | hvu
          · have ha1 : bit r1 a = true := by rw [bit_neg] at hr1; cases hq : bit r1 a; rw [hq] at hr1; exact Bool.noConfusion hr1; rfl
            have ha2 : bit r2 a = true := (hprop a (Finset.mem_insert_self ..)).2.1 ha1
            rw [bit_neg, ha2] at vp; exact Bool.noConfusion vp
          · have := (hprop v (Finset.mem_insert_of_mem hvu)).2.2 vp; rw [this] at vq; exact Bool.noConfusion vq
        · obtain ⟨v, hv, vp, vq⟩ := h9 hl rfl (r := r0) (s := r1) ((bit_W r0 T).trans ht0) ((bit_W r1 T).trans ht1)
          rcases Finset.mem_insert.mp hv with rfl | hvu
          · rw [hr1] at vq; exact Bool.noConfusion vq
          · have := (hprop v (Finset.mem_insert_of_mem hvu)).1 vp; rw [this] at vq; exact Bool.noConfusion vq
      · refine ih _ ht fun v hv => ?_
        rcases Finset.mem_insert.mp hv with rfl | hvu
        · have pa := hprop a (Finset.mem_insert_self ..)
          have pb := hprop b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
          exact ⟨xg0 hd pa.1 pb.1, xg0 hd pa.2.1 pb.2.1, xg0 hd pa.2.2 pb.2.2⟩
        · exact hprop v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvu))
  intro run
  exact core k (l.map W).toFinset run hS
theorem bg0 {T k S} (h : Live false T k S) : Live true T k S := by
  induction h using Live.ind with
  | stop hp => exact Live.stop hp
  | binary hd ha hb hab hf _ ih => exact Live.binary (hd.elim (fun h2 => Or.inr ⟨rfl, by omega⟩) (fun h => Bool.noConfusion h.1)) ha hb hab hf ih
theorem gg0 {f : Row → Row} {r : Nat} {goal : Sig} (nc : ¬v9 (d0 f (observe goal))) :
    ∀ {k : Nat} {S : Finset Sig} (_h : rx0 r goal k S) {roots : List (Wire Row)} {p : Nat} {bank : List (Wire Row)}
      (_hp : Reach true roots p bank) (v : List Sig) (_hv : v.Nodup) (_heq : v.toFinset = S)
      (_hs : ∀ a ∈ v, j0 true bank (d0 f (observe a))),
      ∃ q next, Reach true roots q next ∧ j0 true next (d0 f (observe goal)) ∧
        q + mass ((v.map observe).map (d0 f)) ≤ p + k := by
  classical
  induction r with
  | zero =>
    rintro k S ⟨k', hk, hl⟩ roots p bank hp v hv heq hs
    have hr := d3 f (x2 (bg0 hl) v hv heq)
    have hsup : j1 true bank ((v.map observe).map (d0 f)) := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
      exact hs a ha
    obtain ⟨q, next, hq, hg, hle⟩ := y3 nc hr roots hp hsup
    exact ⟨q, next, hq, hg, by omega⟩
  | succ r ih_r =>
    intro k
    induction k with
    | zero =>
      intro S h roots p bank hp v hv heq hs
      rcases h with ⟨rfl, _⟩ | ⟨U, a, rfl, _, hfresh, hprev⟩
      · have hpg : v.Perm [goal] := List.perm_of_nodup_nodup_toFinset_eq hv (List.nodup_singleton _) (by rw [heq]; rfl)
        have hvg : v = [goal] := by
          cases v with
          | nil => exact absurd hpg.length_eq (by simp)
          | cons x xs =>
            cases xs with
            | nil =>
              have hm : x ∈ [goal] := hpg.mem_iff.mp (List.mem_cons_self ..)
              rw [List.mem_singleton.mp hm]
            | cons y ys => exact absurd hpg.length_eq (by simp)
        subst hvg
        have hav := hs goal (List.mem_cons_self ..)
        simp only [List.map_cons, List.map_nil, mass, List.sum_cons, List.sum_nil, cost, nc, ite_false, Nat.add_zero]
        exact ⟨p, bank, hp, hav, Nat.le_refl _⟩
      · have ha_mem : a ∈ v := List.mem_toFinset.mp (heq.symm ▸ Finset.mem_insert_self ..)
        let rest := v.erase a
        let ka := decide (a ∈ U)
        let v' := neg a :: kept ka a rest
        have hr_nd : rest.Nodup := hv.erase _
        have ha_nr : a ∉ rest := hv.not_mem_erase
        have he_rest : rest.toFinset = U.erase a := by
          rw [show rest = v.erase a by rfl, c8 hv a, heq]
          ext x; simp only [Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hx, hm⟩ => ⟨hx, hm.elim (fun h => absurd h hx) id⟩, fun ⟨hx, hm⟩ => ⟨hx, Or.inr hm⟩⟩
        have hk_fin : (kept ka a rest).toFinset = U := by
          rw [x0, he_rest]
          cases hka : ka <;> dsimp only [ka] at hka
          · simp only [hka, Bool.false_eq_true, ↓reduceIte]
            have hau : a ∉ U := by intro h; simp [ka, h] at hka
            ext x; simp only [Finset.mem_erase]
            exact ⟨fun h => h.2, fun hx => ⟨fun e => hau (e ▸ hx), hx⟩⟩
          · simp only [hka, ↓reduceIte]; exact Finset.insert_erase (by simpa [ka] using hka)
        have hnd' : v'.Nodup := by
          have hk_nd := y9 ka a rest hr_nd ha_nr
          refine List.nodup_cons.mpr ⟨?_, hk_nd⟩
          intro hm; exact hfresh (Finset.mem_insert_of_mem (hk_fin ▸ List.mem_toFinset.mpr hm))
        have heq' : v'.toFinset = insert (neg a) U := by
          change (neg a :: kept ka a rest).toFinset = _; rw [List.toFinset_cons, hk_fin]
        have hs' : ∀ x ∈ v', j0 true bank (d0 f (observe x)) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · have hev : d0 f (observe (neg a)) = inv (d0 f (observe a)) := by
              funext z; change bit (f z) (neg a) = !(bit (f z) a); exact bit_neg _ _
            rw [hev]
            exact j6 rfl (hs a ha_mem)
          · rcases mem_kept hx with hxa | hx
            · rw [hxa]; exact hs a ha_mem
            · exact hs x (List.mem_of_mem_erase hx)
        obtain ⟨q, next, hq, hg, hle⟩ := ih_r hprev hp v' hnd' heq' hs'
        have hperm : (a :: rest).Perm v := List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩) hv (by
          rw [List.toFinset_cons, he_rest, heq]
          ext x; simp only [Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr h'.2), fun h => h.elim Or.inl (fun hx => by by_cases e : x = a; exact Or.inl e; exact Or.inr ⟨e, hx⟩)⟩)
        have hmass_v : mass ((v.map observe).map (d0 f)) =
            cost (d0 f (observe a)) + mass ((rest.map observe).map (d0 f)) := by
          have hm_eq := ((hperm.map observe).map (d0 f)).map cost |>.sum_eq
          change mass (((a :: rest).map observe).map (d0 f)) = mass ((v.map observe).map (d0 f)) at hm_eq
          rw [← hm_eq, List.map_cons, List.map_cons, j2]
        have hna_obs : d0 f (observe (neg a)) = inv (d0 f (observe a)) := by
          funext z; change bit (f z) (neg a) = !(bit (f z) a); exact bit_neg _ _
        have hmap_k : ((kept ka a rest).map observe).map (d0 f) =
            kept ka (d0 f (observe a)) ((rest.map observe).map (d0 f)) := by
          cases ka <;> rfl
        have hmass_v' : mass ((v'.map observe).map (d0 f)) =
            cost (d0 f (observe a)) + mass (kept ka (d0 f (observe a)) ((rest.map observe).map (d0 f))) := by
          change mass (((neg a :: kept ka a rest).map observe).map (d0 f)) = _
          rw [List.map_cons, List.map_cons, j2, hna_obs, j5, hmap_k]
        have hmk := j3 (d0 f (observe a)) ((rest.map observe).map (d0 f)) ka
        exact ⟨q, next, hq, hg, by omega⟩
    | succ k ih_k =>
      intro S h roots p bank hp v hv heq hs
      rcases h with ⟨rfl, _⟩ | ⟨U, a, rfl, _, hfresh, hprev⟩ | ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, ht⟩
      · have hpg : v.Perm [goal] := List.perm_of_nodup_nodup_toFinset_eq hv (List.nodup_singleton _) (by rw [heq]; rfl)
        have hvg : v = [goal] := by
          cases v with
          | nil => exact absurd hpg.length_eq (by simp)
          | cons x xs =>
            cases xs with
            | nil =>
              have hm : x ∈ [goal] := hpg.mem_iff.mp (List.mem_cons_self ..)
              rw [List.mem_singleton.mp hm]
            | cons y ys => exact absurd hpg.length_eq (by simp)
        subst hvg
        have hav := hs goal (List.mem_cons_self ..)
        simp only [List.map_cons, List.map_nil, mass, List.sum_cons, List.sum_nil, cost, nc, ite_false, Nat.add_zero]
        exact ⟨p, bank, hp, hav, by omega⟩
      · have ha_mem : a ∈ v := List.mem_toFinset.mp (heq.symm ▸ Finset.mem_insert_self ..)
        let rest := v.erase a
        let ka := decide (a ∈ U)
        let v' := neg a :: kept ka a rest
        have hr_nd : rest.Nodup := hv.erase _
        have ha_nr : a ∉ rest := hv.not_mem_erase
        have he_rest : rest.toFinset = U.erase a := by
          rw [show rest = v.erase a by rfl, c8 hv a, heq]
          ext x; simp only [Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hx, hm⟩ => ⟨hx, hm.elim (fun h => absurd h hx) id⟩, fun ⟨hx, hm⟩ => ⟨hx, Or.inr hm⟩⟩
        have hk_fin : (kept ka a rest).toFinset = U := by
          rw [x0, he_rest]
          cases hka : ka <;> dsimp only [ka] at hka
          · simp only [hka, Bool.false_eq_true, ↓reduceIte]
            have hau : a ∉ U := by intro h; simp [ka, h] at hka
            ext x; simp only [Finset.mem_erase]
            exact ⟨fun h => h.2, fun hx => ⟨fun e => hau (e ▸ hx), hx⟩⟩
          · simp only [hka, ↓reduceIte]; exact Finset.insert_erase (by simpa [ka] using hka)
        have hnd' : v'.Nodup := by
          have hk_nd := y9 ka a rest hr_nd ha_nr
          refine List.nodup_cons.mpr ⟨?_, hk_nd⟩
          intro hm; exact hfresh (Finset.mem_insert_of_mem (hk_fin ▸ List.mem_toFinset.mpr hm))
        have heq' : v'.toFinset = insert (neg a) U := by
          change (neg a :: kept ka a rest).toFinset = _; rw [List.toFinset_cons, hk_fin]
        have hs' : ∀ x ∈ v', j0 true bank (d0 f (observe x)) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · have hev : d0 f (observe (neg a)) = inv (d0 f (observe a)) := by
              funext z; change bit (f z) (neg a) = !(bit (f z) a); exact bit_neg _ _
            rw [hev]
            exact j6 rfl (hs a ha_mem)
          · rcases mem_kept hx with hxa | hx
            · rw [hxa]; exact hs a ha_mem
            · exact hs x (List.mem_of_mem_erase hx)
        obtain ⟨q, next, hq, hg, hle⟩ := ih_r hprev hp v' hnd' heq' hs'
        have hperm : (a :: rest).Perm v := List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩) hv (by
          rw [List.toFinset_cons, he_rest, heq]
          ext x; simp only [Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr h'.2), fun h => h.elim Or.inl (fun hx => by by_cases e : x = a; exact Or.inl e; exact Or.inr ⟨e, hx⟩)⟩)
        have hmass_v : mass ((v.map observe).map (d0 f)) =
            cost (d0 f (observe a)) + mass ((rest.map observe).map (d0 f)) := by
          have hm_eq := ((hperm.map observe).map (d0 f)).map cost |>.sum_eq
          change mass (((a :: rest).map observe).map (d0 f)) = mass ((v.map observe).map (d0 f)) at hm_eq
          rw [← hm_eq, List.map_cons, List.map_cons, j2]
        have hna_obs : d0 f (observe (neg a)) = inv (d0 f (observe a)) := by
          funext z; change bit (f z) (neg a) = !(bit (f z) a); exact bit_neg _ _
        have hmap_k : ((kept ka a rest).map observe).map (d0 f) =
            kept ka (d0 f (observe a)) ((rest.map observe).map (d0 f)) := by
          cases ka <;> rfl
        have hmass_v' : mass ((v'.map observe).map (d0 f)) =
            cost (d0 f (observe a)) + mass (kept ka (d0 f (observe a)) ((rest.map observe).map (d0 f))) := by
          change mass (((neg a :: kept ka a rest).map observe).map (d0 f)) = _
          rw [List.map_cons, List.map_cons, j2, hna_obs, j5, hmap_k]
        have hmk := j3 (d0 f (observe a)) ((rest.map observe).map (d0 f)) ka
        exact ⟨q, next, hq, hg, by omega⟩
      · have ha_mem : a ∈ v := List.mem_toFinset.mp (heq.symm ▸ Finset.mem_insert_self ..)
        have hb_mem : b ∈ v := List.mem_toFinset.mp (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
        let rest := (v.erase a).erase b
        let ka := decide (a ∈ U)
        let kb := decide (b ∈ U)
        let v' := bin d a b :: kept ka a (kept kb b rest)
        have er : rest.toFinset = (v.toFinset.erase a).erase b := by
          rw [show rest = (v.erase a).erase b by rfl, c8 (hv.erase _) b, c8 hv a]
        have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
          ext j; simp only [Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
                 fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
        have ke : (kept ka a (kept kb b rest)).toFinset = U := by
          rw [x0, x0, er, heq, her]; exact x1 a b U
        have rn : rest.Nodup := (hv.erase _).erase _
        have ar : a ∉ rest := fun h => hv.not_mem_erase (List.mem_of_mem_erase h)
        have br : b ∉ rest := (hv.erase a).not_mem_erase
        have nk := y9 kb b rest rn br
        have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
        have hnd' : v'.Nodup := by
          refine List.nodup_cons.mpr ⟨?_, y9 ka a _ nk ax⟩
          intro h; exact hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
        have heq' : v'.toFinset = insert (bin d a b) U := by
          change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
        have hperm : (a :: b :: rest).Perm v := by
          apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, rn⟩⟩) hv
          rw [List.toFinset_cons, List.toFinset_cons, er, heq, her]
          ext j; simp only [Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
                 fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
        obtain ⟨p', bank', hp', hcomb, hadv, hcost⟩ :=
          y2 roots d (Or.inl hd) hp (hs a ha_mem) (hs b hb_mem)
        have hbin_obs : d0 f (observe (bin d a b)) = comb d (d0 f (observe a)) (d0 f (observe b)) := by
          rw [y7, d2]
        have hs' : ∀ x ∈ v', j0 true bank' (d0 f (observe x)) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [hbin_obs]; exact hcomb
          · rcases mem_kept hx with hxa | hx
            · rw [hxa]; exact hadv _ (hs a ha_mem)
            · rcases mem_kept hx with hxb | hx
              · rw [hxb]; exact hadv _ (hs b hb_mem)
              · exact hadv _ (hs x (List.mem_of_mem_erase (List.mem_of_mem_erase hx)))
        obtain ⟨q, next, hq, hg, hle⟩ := ih_k ht hp' v' hnd' heq' hs'
        have hmass_v : mass ((v.map observe).map (d0 f)) =
            cost (d0 f (observe a)) + (cost (d0 f (observe b)) + mass ((rest.map observe).map (d0 f))) := by
          have hm_eq := ((hperm.map observe).map (d0 f)).map cost |>.sum_eq
          change mass (((a :: b :: rest).map observe).map (d0 f)) = mass ((v.map observe).map (d0 f)) at hm_eq
          rw [← hm_eq, List.map_cons, List.map_cons, List.map_cons, List.map_cons, j2, j2]
        have hmap_k1 : ((kept ka a (kept kb b rest)).map observe).map (d0 f) =
            kept ka (d0 f (observe a)) (kept kb (d0 f (observe b)) ((rest.map observe).map (d0 f))) := by
          cases ka <;> cases kb <;> rfl
        have hmass_v' : mass ((v'.map observe).map (d0 f)) =
            cost (d0 f (observe (bin d a b))) +
            mass (kept ka (d0 f (observe a)) (kept kb (d0 f (observe b)) ((rest.map observe).map (d0 f)))) := by
          change mass (((bin d a b :: kept ka a (kept kb b rest)).map observe).map (d0 f)) = _
          rw [List.map_cons, List.map_cons, j2, hmap_k1]
        have hmk1 := j3 (d0 f (observe a)) (kept kb (d0 f (observe b)) ((rest.map observe).map (d0 f))) ka
        have hmk2 := j3 (d0 f (observe b)) ((rest.map observe).map (d0 f)) kb
        rw [← hbin_obs] at hcost
        exact ⟨q, next, hq, hg, by omega⟩
def fg0 (k : Nat) (l : List Nat) (c : CutV) : Bool :=
  match vk0 true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
theorem cg0 {r T Tp k : Nat} {R : List Nat} {l : List Nat} {c : CutV}
    (hTp : Nat.beq (g5 T) Tp = true) (hc : CutP true R Tp c)
    (nd : (l.map W).Nodup) (h : fg0 k l c = true) :
    dx0 r (W T) k (l.map W).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hwt : W Tp = W T ∨ W Tp = neg (W T) := by
    rw [← hTpEq]
    cases ht0 : T.testBit 0
    · left; simp only [ht0, Bool.false_eq_true, ite_false]
    · right; simp only [ht0, ite_true]; change W (Nat.xor T full) = neg (W T); exact px0 T
  have ncT : ¬v9 (d0 f (observe (W T))) := by
    rcases hwt with e | e
    · rwa [← e]
    · intro hc'; apply nc
      have e2 : d0 f (observe (W Tp)) = inv (d0 f (observe (W T))) := by
        rw [e]; funext z; change bit (f z) (neg (W T)) = !(bit (f z) (W T)); exact bit_neg _ _
      rw [e2]; exact j4 hc'
  have loT : ∀ p bs, Reach true (roots.map observe) p bs → j0 true bs (d0 f (observe (W T))) → c.2.1 ≤ p := by
    intro p bs hbs ha
    rcases hwt with e | e
    · exact lo p bs hbs (e.symm ▸ ha)
    · apply lo p bs hbs
      have e2 : d0 f (observe (W Tp)) = inv (d0 f (observe (W T))) := by
        rw [e]; funext z; change bit (f z) (neg (W T)) = !(bit (f z) (W T)); exact bit_neg _ _
      rw [e2]; exact j6 rfl ha
  unfold fg0 at h
  cases hr0 : vk0 true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    rw [Nat.blt_eq] at h; simp only [Nat.add_eq] at h
    obtain ⟨hav, hs0⟩ := hk0 dom hP l 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    have hs_l : ∀ a ∈ l.map W, j0 true bank (d0 f (observe a)) := by
      intro a ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact hav x hx
    intro run
    obtain ⟨q, next, hq, hg, hle⟩ := gg0 ncT run hr (l.map W) nd rfl hs_l
    have hqle := loT q next hq hg
    have hsum := bk0 dom l
    have hmeq : ((l.map W).map observe).map (d0 f) = l.map (RF f) := by
      rw [List.map_map, List.map_map]; rfl
    rw [hmeq] at hle
    omega
theorem pg0 (f : Row → Row) (a : Sig) : yz0 f (neg a) = neg (yz0 f a) := by
  apply q5; intro r; rw [bit_neg, bit_rename, bit_rename, bit_neg]
private lemma mg0 {p1 p2 : Nat → Finset Sig → Prop} (f : Row → Row) (onto : Function.Surjective f)
    (hp : ∀ k S, p1 k S → p2 k (S.image (yz0 f))) :
    ∀ {T k S}, mx0 p1 T k S → mx0 p2 (yz0 f T) k (S.image (yz0 f))
  | T, k, S, h => by
    have inj := bz0 f onto
    obtain ⟨fz, fo⟩ := gz0 f
    have pp (v) (p : proper v) : proper (yz0 f v) :=
      ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
    induction k generalizing S with
    | zero =>
      rcases h with ⟨rfl, ht⟩ | ⟨U, a, rfl, ha, hfresh, hprev⟩
      · simp only [Finset.image_singleton]; exact Or.inl ⟨rfl, pp _ ht⟩
      · have fresh' : neg (yz0 f a) ∉ (insert a U).image (yz0 f) := by
          intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm
          exact hfresh (inj (eq.trans (pg0 f a).symm) ▸ hv)
        simp only [Finset.image_insert] at fresh' ⊢
        exact Or.inr ⟨U.image (yz0 f), yz0 f a, rfl, pp _ ha, fresh', by rw [← pg0, ← Finset.image_insert]; exact hp _ _ hprev⟩
    | succ k ih =>
      rcases h with ⟨rfl, ht⟩ | ⟨U, a, rfl, ha, hfresh, hprev⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, ht⟩
      · simp only [Finset.image_singleton]; exact Or.inl ⟨rfl, pp _ ht⟩
      · have fresh' : neg (yz0 f a) ∉ (insert a U).image (yz0 f) := by
          intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm
          exact hfresh (inj (eq.trans (pg0 f a).symm) ▸ hv)
        simp only [Finset.image_insert] at fresh' ⊢
        exact Or.inr (Or.inl ⟨U.image (yz0 f), yz0 f a, rfl, pp _ ha, fresh', by rw [← pg0, ← Finset.image_insert]; exact hp _ _ hprev⟩)
      · have fresh' : bin d (yz0 f a) (yz0 f b) ∉ (insert a (insert b U)).image (yz0 f) := by
          intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm
          exact hfresh (inj (eq.trans (xz0 f d a b).symm) ▸ hv)
        simp only [Finset.image_insert] at fresh' ⊢
        exact Or.inr (Or.inr ⟨U.image (yz0 f), yz0 f a, yz0 f b, d, hd, rfl, pp _ ha, pp _ hb, fun e => hab (inj e), fresh', by rw [← xz0, ← Finset.image_insert]; exact ih _ ht⟩)
theorem rg0 {r T k S} (h : rx0 r T k S) (f : Row → Row) (onto : Function.Surjective f) :
    rx0 r (yz0 f T) k (S.image (yz0 f)) := by
  induction r generalizing T k S with
  | zero => obtain ⟨k', hk, hl⟩ := h; exact ⟨k', hk, fz0 hl f onto⟩
  | succ r ih => exact mg0 f onto (fun _ _ hr => ih hr) h
theorem dg0 {r T k} (l : List Nat) (hT : dz0 T l = true) (s : List Nat)
    (h : dx0 r (W T) k ((s.map (permN l)).map W).toFinset) : dx0 r (W T) k (s.map W).toFinset := by
  simp only [dz0, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (_h : dx0 r (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      dx0 r (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show s.map (permN []) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : dx0 r (W (cz0 i T)) k ((s.map (cz0 i)).map W).toFinset := by
        apply ih hl' (cz0 i T) (s.map (cz0 i))
        have e1 : (s.map (cz0 i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (cz0 i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro run
      have onto : Function.Surjective (sig i) := fun r' => ⟨sig i r', (swap_facts ⟨i, hi⟩ r').2⟩
      have r2 := rg0 run (sig i) onto
      rw [← mz0 i hi T] at r2
      apply hs'
      have e : ((s.map (cz0 i)).map W).toFinset = (s.map W).toFinset.image (yz0 (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, mz0 i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
theorem qf0 {r k : Nat} {T : Sig} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (hNot : 0 < r → ∀ a ∈ ws, ∀ ka : Bool, neg a ∉ ws → proper (neg a) →
      (neg a :: kept ka a (ws.erase a)).length ≤ k + 1 →
      dx0 (r - 1) T k (neg a :: kept ka a (ws.erase a)).toFinset)
    (hBin : 0 < k → ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, d < 2 → ∀ ka kb : Bool, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (c7 ws a b d ka kb).length ≤ k →
      dx0 r T (k - 1) (c7 ws a b d ka kb).toFinset) :
    dx0 r T k ws.toFinset := by
  classical
  have stepNot : ∀ {r' k' S}, S = ws.toFinset → (∃ U a, S = insert a U ∧ proper a ∧ neg a ∉ S ∧ rx0 r' T k' (insert (neg a) U)) →
      r = r' + 1 → k = k' → False := by
    intro r' k' S he ⟨U, a, eS, ha, hf, hn_l⟩ er ek
    subst er ek
    have am : a ∈ ws := List.mem_toFinset.mp (he ▸ eS.symm ▸ Finset.mem_insert_self ..)
    have fresh : neg a ∉ ws := fun h => hf (he.symm ▸ List.mem_toFinset.mpr h)
    have hna : proper (neg a) := k3 (by rwa [neg_neg'])
    let ka := decide (a ∈ U)
    let rest := ws.erase a
    have er' : rest.toFinset = U.erase a := by
      rw [show rest = ws.erase a by rfl, c8 hn a, ← he, eS]
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hx, hm⟩ => ⟨hx, hm.elim (fun h => absurd h hx) id⟩, fun ⟨hx, hm⟩ => ⟨hx, Or.inr hm⟩⟩
    have ke : (kept ka a rest).toFinset = U := by
      rw [x0, er']
      cases hka : ka <;> dsimp only [ka] at hka
      · simp only [hka, Bool.false_eq_true, ↓reduceIte]
        have hau : a ∉ U := by intro h; simp [ka, h] at hka
        ext x; simp only [Finset.mem_erase]
        exact ⟨fun h => h.2, fun hx => ⟨fun e => hau (e ▸ hx), hx⟩⟩
      · simp only [hka, ↓reduceIte]; exact Finset.insert_erase (by simpa [ka] using hka)
    have nd : (neg a :: kept ka a rest).Nodup := by
      have rn := hn.erase a
      refine List.nodup_cons.mpr ⟨?_, y9 ka a rest rn hn.not_mem_erase⟩
      intro hm; exact hf (eS.symm ▸ Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr hm))
    have eq : (neg a :: kept ka a rest).toFinset = insert (neg a) U := by
      rw [List.toFinset_cons, ke]
    have sc := hh0 hn_l
    have len : (neg a :: kept ka a rest).length ≤ k + 1 := by
      rw [← List.toFinset_card_of_nodup nd, eq]; exact sc
    exact hNot (Nat.succ_pos _) a am ka fresh hna len (eq.symm ▸ hn_l)
  have stepBin : ∀ {k'}, k = k' + 1 →
      (∀ (l' : Nat) {U a b d}, d < 2 → ws.toFinset = insert a (insert b U) → proper a → proper b → a ≠ b →
        bin d a b ∉ ws.toFinset → rx0 r T l' (insert (bin d a b) U) → l' ≤ k' → False) := by
    intro k' ek l' U a b d hd he ha hb hab hf tail hl
    subst ek
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self ..)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have fresh : bin d a b ∉ ws := fun h => hf (List.mem_toFinset.mpr h)
    have hz := yh0 tail _ (Finset.mem_insert_self ..)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, c8 (hn.erase _) b, c8 hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [x0, x0, er, he, her]; exact x1 a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => hn.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := y9 kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (c7 ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, y9 ka a _ nk ax⟩
      intro h; exact hf (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (c7 ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := hh0 tail
    have len : (c7 ws a b d ka kb).length ≤ k' + 1 := by
      rw [← List.toFinset_card_of_nodup nd, eq]; omega
    have tail' : rx0 r T k' (insert (bin d a b) U) := by
      have hadd : ∀ m, rx0 r T (l' + m) (insert (bin d a b) U) := by
        intro m; induction m with
        | zero => exact tail
        | succ m ihm => exact gh0 ihm
      have hsub : l' + (k' - l') = k' := by omega
      exact hsub ▸ hadd (k' - l')
    exact hBin (Nat.succ_pos _) a am b bm d hd ka kb hab fresh hz (by omega) (eq.symm ▸ tail')
  intro run
  cases r with
  | zero =>
    obtain ⟨k', hk, hl⟩ := run
    cases k' with
    | zero =>
      obtain ⟨h1, _⟩ := hl
      exact out (List.mem_toFinset.mp (h1.symm ▸ Finset.mem_singleton_self _))
    | succ k'' =>
      obtain ⟨U, a, b, d, hd, eS, ha, hb, hab, hf, tail⟩ := hl
      cases k with
      | zero => omega
      | succ k0 =>
        have hd2 : d < 2 := by rcases hd with h | ⟨h, _⟩; exact h; exact Bool.noConfusion h
        exact stepBin rfl k'' hd2 eS ha hb hab (eS.symm ▸ hf) ⟨k'', Nat.le_refl _, tail⟩ (by omega)
  | succ r' =>
    cases k with
    | zero =>
      rcases run with ⟨h1, _⟩ | ⟨U, a, eS, ha, hf, hn_l⟩
      · exact out (List.mem_toFinset.mp (h1.symm ▸ Finset.mem_singleton_self _))
      · exact stepNot rfl ⟨U, a, eS, ha, hf, hn_l⟩ rfl rfl
    | succ k' =>
      rcases run with ⟨h1, _⟩ | ⟨U, a, eS, ha, hf, hn_l⟩ | ⟨U, a, b, d, hd, eS, ha, hb, hab, hf, ht⟩
      · exact out (List.mem_toFinset.mp (h1.symm ▸ Finset.mem_singleton_self _))
      · exact stepNot rfl ⟨U, a, eS, ha, hf, hn_l⟩ rfl rfl
      · exact stepBin rfl k' hd eS ha hb hab hf ht (Nat.le_refl _)
def kf0 (r_ch k_ch n_ch4 thresh1 nl : Nat) (ch4ms : List (List Ch4M)) (cuts : List (List CutV))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (kid : List Nat) (h : Nat) : Bool :=
  bif Nat.blt h n_ch4 then
    Nat.beq r_ch 1 &&
    (match m6 ch4ms h with
     | some m => yg0 kid m
     | none => false)
  else bif Nat.blt h thresh1 then
    (match m6 cuts (Nat.sub h n_ch4) with
     | some c => fg0 k_ch kid c
     | none => false)
  else
    let d := Nat.sub h thresh1
    match nth perms (Nat.div d nl), m6 nx (Nat.mod d nl) with
    | some l, some st =>
      Nat.beq kid.length st.length &&
      (bif l.isEmpty then kid.all (fun w => mem1 w st) else kid.all (fun w => mem1 (permN l w) st))
    | _, _ => false
def zf0 (r_ch k_ch n_ch4 thresh1 nl : Nat) (bpM bpF : bb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx : List (List (List Nat))) (kid : List Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt (Nat.add k_ch 1) kid.length then some hs
  else
    let isFnot := Nat.blt 0 r_ch
    let sep := bif isFnot then mb0 true bpF kid else mb0 false bpM kid
    if sep then some hs
    else match hs with
      | h :: hs' => if kf0 r_ch k_ch n_ch4 thresh1 nl ch4ms cuts perms nx kid h then some hs' else none
      | [] => none
theorem vf0 {T Tp : Nat} {R MTs_m XTs_m MTs_f XTs_f : List Nat} {bpM bpF : bb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)}
    (hTp : Nat.beq (g5 T) Tp = true)
    (hSepM : fb0 T MTs_m XTs_m bpM)
    (hSepF : fb0 T MTs_f XTs_f bpF)
    (hCh4 : ch4s.all (vg0 T) = true)
    (hCut : ∀ c ∈ cuts, CutP true R Tp c)
    (hPerm : perms.all (dz0 T) = true)
    {r_ch k_ch : Nat} {next : List (List Nat)} (hn : qh0 r_ch T k_ch next)
    {kid hs hs' : List Nat} (nd : (kid.map W).Nodup) (sub : ∀ x ∈ kid, x < 2 ^ 64)
    (h : zf0 r_ch k_ch ch4s.length (ch4s.length + cuts.length) next.length bpM bpF
      (p9 (ch4s.map jg0)) (p9 cuts) perms (p9 next) kid hs = some hs') :
    dx0 r_ch (W T) k_ch (kid.map W).toFinset := by
  unfold zf0 at h
  dsimp only at h
  cases hsz : Nat.blt (Nat.add k_ch 1) kid.length
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
    cases hsep : bif Nat.blt 0 r_ch then mb0 true bpF kid else mb0 false bpM kid
    · simp only [hsep, Bool.false_eq_true, ↓reduceIte] at h
      cases hs with
      | nil => cases h
      | cons hd tl =>
        dsimp only at h
        cases hh : kf0 r_ch k_ch ch4s.length (ch4s.length + cuts.length) next.length
            (p9 (ch4s.map jg0)) (p9 cuts) perms (p9 next) kid hd
        · rw [hh] at h; cases h
        · unfold kf0 at hh; dsimp only at hh
          cases h1 : Nat.blt hd ch4s.length
          · rw [h1, Bool.cond_false] at hh
            cases h2 : Nat.blt hd (ch4s.length + cuts.length)
            · rw [h2, Bool.cond_false] at hh
              cases hp1 : nth perms (Nat.div (Nat.sub hd (ch4s.length + cuts.length)) next.length) with
              | none => rw [hp1] at hh; exact Bool.noConfusion hh
              | some l =>
                cases hn1 : m6 (p9 next) (Nat.mod (Nat.sub hd (ch4s.length + cuts.length)) next.length) with
                | none => rw [hp1, hn1] at hh; exact Bool.noConfusion hh
                | some st =>
                  rw [hp1, hn1] at hh; dsimp only at hh
                  rw [Bool.and_eq_true] at hh
                  obtain ⟨hlen, hall0⟩ := hh
                  have hall : ∀ x ∈ kid, mem1 (permN l x) st = true := by
                    cases hel : l.isEmpty
                    · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
                    · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
                      have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
                      subst hl0; exact hall0
                  have hsym := List.all_eq_true.mp hPerm l (p8 hp1)
                  have hlt5 : ∀ j ∈ l, j < 5 := by
                    simp only [dz0, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
                  apply dg0 l hsym kid
                  have hsub : ((kid.map (permN l)).map W).toFinset ⊆ (st.map W).toFinset := by
                    intro v hv
                    rw [List.mem_toFinset, List.mem_map] at hv
                    obtain ⟨y, hy, rfl⟩ := hv
                    rw [List.mem_map] at hy
                    obtain ⟨x, hx, rfl⟩ := hy
                    obtain ⟨z, hz, he⟩ := List.any_eq_true.mp (hall x hx)
                    rw [List.mem_toFinset]
                    exact List.mem_map.mpr ⟨z, hz, by rw [Nat.eq_of_beq_eq_true he]⟩
                  have ndp : ((kid.map (permN l)).map W).Nodup := by
                    have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
                      intro kr
                      induction kr with
                      | nil => intro _; exact List.nodup_nil
                      | cons x xs ih =>
                        intro hdx
                        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hdx ⊢
                        refine ⟨?_, ih hdx.2⟩
                        rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                        exact hdx.1 ⟨y, hy, rz0 l hlt5 he⟩
                    exact hgen _ nd
                  have hcard : (st.map W).toFinset.card ≤ ((kid.map (permN l)).map W).toFinset.card := by
                    rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
                    have hle := List.toFinset_card_le (st.map W)
                    rw [List.length_map] at hle
                    exact hle
                  rw [Finset.eq_of_subset_of_card_le hsub hcard]
                  exact hn st (m7 hn1)
            · rw [h2, Bool.cond_true] at hh
              cases hg : m6 (p9 cuts) (Nat.sub hd ch4s.length) with
              | none => rw [hg] at hh; exact Bool.noConfusion hh
              | some c => rw [hg] at hh; exact cg0 hTp (hCut c (m7 hg)) nd hh
          · rw [h1, Bool.cond_true, Bool.and_eq_true] at hh
            obtain ⟨hr1, hm⟩ := hh
            have er1 : r_ch = 1 := Nat.eq_of_beq_eq_true hr1
            subst er1
            cases hg : m6 (p9 (ch4s.map jg0)) hd with
            | none => rw [hg] at hm; exact Bool.noConfusion hm
            | some m =>
              rw [hg] at hm
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (m7 hg)
              exact hg0 c (List.all_eq_true.mp hCh4 c hc) hm
    · simp only [hsep, ↓reduceIte] at h
      cases hb0 : Nat.blt 0 r_ch
      · rw [hb0, Bool.cond_false] at hsep
        have hr0 : r_ch = 0 := by
          by_contra hrp; have : 0 < r_ch := Nat.pos_of_ne_zero hrp
          have hbt : Nat.blt 0 r_ch = true := Nat.blt_eq.mpr this
          rw [hbt] at hb0; exact Bool.noConfusion hb0
        exact db0 hSepM (fun _ => hr0) sub hsep
      · rw [hb0, Bool.cond_true] at hsep
        exact db0 hSepF (fun hh => Bool.noConfusion hh) sub hsep
  · intro run
    have sc := hh0 run
    rw [List.toFinset_card_of_nodup nd, List.length_map] at sc
    rw [Nat.blt_eq] at hsz; simp only [Nat.add_eq] at hsz
    omega
def jf0 (r_ch k n_ch4 thresh1 nl_not : Nat) (bpM bpF : bb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not : List (List (List Nat))) (rest : List Nat) (a z : Nat) (ka : Bool) (hs : List Nat) : Option (List Nat) :=
  zf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not (zb0 rest a z ka) hs
def yf0 (r_ch k n_ch4 thresh1 nl_not : Nat) (bpM bpF : bb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not : List (List (List Nat))) (s : List Nat) (a : Nat) (pref as hs : List Nat) : Option (List Nat) :=
  let z := Nat.xor a full
  if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
  else match jf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not (pref ++ as) a z true hs with
    | none => none
    | some hs1 => jf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not (pref ++ as) a z false hs1
def xf0 (r_ch k n_ch4 thresh1 nl_not : Nat) (bpM bpF : bb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not : List (List (List Nat))) (s pref : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], hs => some hs
  | a :: as, hs =>
    match yf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s a pref as hs with
    | none => none
    | some hs' => xf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s (a :: pref) as hs'
def hf0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : bb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (hs : List Nat) : Option (List Nat) :=
  zf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (p4 rest a b z ka kb) hs
def bf0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : bb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (s : List Nat) (a b z : Nat) (pref bs hs : List Nat) : Option (List Nat) :=
  if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
  else match hf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (pref ++ bs) a b z true true hs with
    | none => none
    | some hs1 =>
    match hf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (pref ++ bs) a b z true false hs1 with
    | none => none
    | some hs2 =>
    match hf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (pref ++ bs) a b z false true hs2 with
    | none => none
    | some hs3 => hf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (pref ++ bs) a b z false false hs3
def gf0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : bb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (s : List Nat) (a b : Nat) (pref bs hs : List Nat) : Option (List Nat) :=
  match bf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a b (Nat.land a b) pref bs hs with
  | none => none
  | some hs1 => bf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a b (Nat.lor a b) pref bs hs1
def ff0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : bb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (s : List Nat) (a : Nat) (pref : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], hs => some hs
  | b :: bs, hs =>
    match gf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a b pref bs hs with
    | none => none
    | some hs' => ff0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a (b :: pref) bs hs'
def cf0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : bb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (s pref : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], hs => some hs
  | a :: as, hs =>
    match ff0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a pref as hs with
    | none => none
    | some hs' => cf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s (a :: pref) as hs'
def pf0 (r T k n_ch4 thresh1 nl_not nl_bin : Nat) (bpM bpF : bb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not nx_bin : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let hs1 := if Nat.blt 0 r then xf0 (Nat.sub r 1) k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s [] s hs else some hs
    match hs1 with
    | none => none
    | some hs2 =>
      if Nat.blt 0 k then cf0 r (Nat.sub k 1) n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s [] s hs2 else some hs2
def mf0 (r T k n_ch4 thresh1 nl_not nl_bin : Nat) (bpM bpF : bb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not nx_bin : List (List (List Nat))) : List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match pf0 r T k n_ch4 thresh1 nl_not nl_bin bpM bpF ch4ms cuts perms nx_not nx_bin s hs with
    | none => false
    | some hs' => mf0 r T k n_ch4 thresh1 nl_not nl_bin bpM bpF ch4ms cuts perms nx_not nx_bin ss hs'
theorem rf0 {r_ch k n_ch4 thresh1 nl_not : Nat} {bpM bpF : bb0}
    {ch4ms : List (List Ch4M)} {cuts : List (List CutV)} {perms : List (List Nat)}
    {nx_not : List (List (List Nat))} {s : List Nat} :
    ∀ (as pref hs hs_out : List Nat),
    xf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s pref as hs = some hs_out →
    ∀ a ∈ as, ∃ (rest hs' hs_r : List Nat), (a :: rest).Perm (pref ++ as) ∧
      yf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s a [] rest hs' = some hs_r := by
  intro as
  induction as with
  | nil => intro _ _ _ _ a ha; cases ha
  | cons hd tl ih =>
    intro pref hs hs_out hgo a ha
    unfold xf0 at hgo
    cases ht : yf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s hd pref tl hs with
    | none => rw [ht] at hgo; cases hgo
    | some hs1 =>
      rw [ht] at hgo; dsimp only at hgo
      rcases List.mem_cons.mp ha with rfl | ha
      · refine ⟨pref ++ tl, hs, hs1, List.perm_middle.symm, ?_⟩
        simpa only [yf0, List.nil_append] using ht
      · obtain ⟨rest, hs', hs_r, hp', htr'⟩ := ih (hd :: pref) hs1 hs_out hgo a ha
        exact ⟨rest, hs', hs_r, hp'.trans List.perm_middle.symm, htr'⟩
theorem df0 {r k_ch n_ch4 thresh1 nl_bin : Nat} {bpM bpF : bb0}
    {ch4ms : List (List Ch4M)} {cuts : List (List CutV)} {perms : List (List Nat)}
    {nx_bin : List (List (List Nat))} {s : List Nat} {a : Nat} :
    ∀ (bs pref hs hs_out : List Nat),
    ff0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a pref bs hs = some hs_out →
    ∀ b ∈ bs, ∃ (rest hs' hs_r : List Nat), (b :: rest).Perm (pref ++ bs) ∧
      gf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a b [] rest hs' = some hs_r := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ b hb; cases hb
  | cons hd tl ih =>
    intro pref hs hs_out hgo b hb
    unfold ff0 at hgo
    cases hp : gf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a hd pref tl hs with
    | none => rw [hp] at hgo; cases hgo
    | some hs1 =>
      rw [hp] at hgo; dsimp only at hgo
      rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨pref ++ tl, hs, hs1, List.perm_middle.symm, ?_⟩
        simpa only [gf0, bf0, List.nil_append] using hp
      · obtain ⟨rest, hs', hs_r, hpm, hpk⟩ := ih (hd :: pref) hs1 hs_out hgo b hb
        exact ⟨rest, hs', hs_r, hpm.trans List.perm_middle.symm, hpk⟩
theorem qc0 {r k_ch n_ch4 thresh1 nl_bin : Nat} {bpM bpF : bb0}
    {ch4ms : List (List Ch4M)} {cuts : List (List CutV)} {perms : List (List Nat)}
    {nx_bin : List (List (List Nat))} {s : List Nat} :
    ∀ (as pref hs hs_out : List Nat),
    cf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s pref as hs = some hs_out →
    ∀ x ∈ as, ∀ y ∈ as, x ≠ y →
      (∃ (rest hs' hs_r : List Nat), (x :: y :: rest).Perm (pref ++ as) ∧
        gf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s x y [] rest hs' = some hs_r) ∨
      (∃ (rest hs' hs_r : List Nat), (y :: x :: rest).Perm (pref ++ as) ∧
        gf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s y x [] rest hs' = some hs_r) := by
  intro as
  induction as with
  | nil => intro _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro pref hs hs_out hgo x hx y hy hxy
    unfold cf0 at hgo
    cases hb : ff0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s hd pref tl hs with
    | none => rw [hb] at hgo; cases hgo
    | some hs1 =>
      rw [hb] at hgo; dsimp only at hgo
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · obtain ⟨rest, hs', hs_r, hpm, hpk⟩ := df0 tl pref hs hs1 hb y hy'
        exact Or.inl ⟨rest, hs', hs_r, (List.Perm.cons x hpm).trans List.perm_middle.symm, hpk⟩
      · obtain ⟨rest, hs', hs_r, hpm, hpk⟩ := df0 tl pref hs hs1 hb x hx'
        exact Or.inr ⟨rest, hs', hs_r, (List.Perm.cons y hpm).trans List.perm_middle.symm, hpk⟩
      · obtain (⟨rest, hs', hs_r, hpm, hpk⟩ | ⟨rest, hs', hs_r, hpm, hpk⟩) := ih (hd :: pref) hs1 hs_out hgo x hx' y hy' hxy
        · exact Or.inl ⟨rest, hs', hs_r, hpm.trans List.perm_middle.symm, hpk⟩
        · exact Or.inr ⟨rest, hs', hs_r, hpm.trans List.perm_middle.symm, hpk⟩
theorem kc0 {r T Tp k : Nat} {R MTs_m XTs_m MTs_f XTs_f : List Nat} {bpM bpF : bb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)}
    {next_not next_bin : List (List Nat)} {s hs hs_out : List Nat}
    (hT : T < 2 ^ 64)
    (hTp : Nat.beq (g5 T) Tp = true)
    (hSepM : fb0 T MTs_m XTs_m bpM)
    (hSepF : fb0 T MTs_f XTs_f bpF)
    (hCh4 : ch4s.all (vg0 T) = true)
    (hCut : ∀ c ∈ cuts, CutP true R Tp c)
    (hPerm : perms.all (dz0 T) = true)
    (hN : 0 < r → qh0 (r - 1) T k next_not)
    (hB : 0 < k → qh0 r T (k - 1) next_bin)
    (h : pf0 r T k ch4s.length (ch4s.length + cuts.length) next_not.length next_bin.length bpM bpF
      (p9 (ch4s.map jg0)) (p9 cuts) perms (p9 next_not) (p9 next_bin) s hs = some hs_out) :
    dx0 r (W T) k (s.map W).toFinset := by
  unfold pf0 at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hTs⟩ := hpre
    obtain ⟨_, ndW⟩ := m9 ha
    have lt := (m8 ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := f4 (lt x hx) hT e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hTs] at this; exact Bool.noConfusion this
    cases h1 : (if Nat.blt 0 r then xf0 (Nat.sub r 1) k ch4s.length (ch4s.length + cuts.length) next_not.length
        bpM bpF (p9 (ch4s.map jg0)) (p9 cuts) perms (p9 next_not) s [] s hs else some hs) with
    | none => rw [h1] at h; cases h
    | some hs2 =>
      rw [h1] at h; dsimp only at h
      apply qf0 ndW hTm
      · intro hr a' ha' ka fresh hprop hlen
        have hlt_r : Nat.blt 0 r = true := Nat.blt_eq.mpr hr
        simp only [hlt_r, ite_true] at h1
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨rest, hs', hs_r, hperm, htr⟩ := rf0 s [] hs hs2 h1 a ham
        rw [List.nil_append] at hperm
        set z := Nat.xor a full
        have hWz : W z = neg (W a) := px0 a
        have hnot0 : W z ≠ zero := hWz.symm ▸ hprop.1
        have hnot1 : W z ≠ one := hWz.symm ▸ hprop.2
        have hfz : W z ∉ s.map W := hWz.symm ▸ fresh
        have hns := r8 hnot0 hnot1 hfz
        unfold yf0 at htr
        dsimp only at htr
        dsimp only [z] at hns
        simp only [hns, Bool.false_eq_true, ite_false, List.nil_append] at htr
        have rp : ((s.map W).erase (W a)).Perm (rest.map W) := by
          have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1; exact e1.symm
        have ndp : ((a :: rest).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
        simp only [List.map_cons, List.nodup_cons] at ndp
        have nk : (vb0 rest a z ka).Nodup := by
          refine List.nodup_cons.mpr ⟨?_, y9 ka (W a) _ ndp.2 ndp.1⟩
          intro hm; apply hfz
          rcases mem_kept hm with e | e
          · rw [e]; exact List.mem_map_of_mem ham
          · exact (hperm.map W).mem_iff.mp (List.mem_cons_of_mem _ e)
        have sub : ∀ x ∈ zb0 rest a z ka, x < 2 ^ 64 := by
          intro x hx
          rcases mem_kidNotRaw hx with hxz | ⟨_, hxa⟩ | hx
          · rw [hxz]; exact Nat.xor_lt_two_pow (lt a ham) cx0
          · rw [hxa]; exact lt a ham
          · exact lt x (hperm.mem_iff.mp (List.mem_cons_of_mem _ hx))
        have hn_r := hN hr
        have runBr : ∀ {hsA hsB}, jf0 (Nat.sub r 1) k ch4s.length (ch4s.length + cuts.length) next_not.length
            bpM bpF (p9 (ch4s.map jg0)) (p9 cuts) perms (p9 next_not) rest a z ka hsA = some hsB →
            dx0 (r - 1) (W T) k (vb0 rest a z ka).toFinset := by
          intro hsA hsB hbr
          rw [← jb0]
          exact vf0 hTp hSepM hSepF hCh4 hCut hPerm hn_r (xb0 nk) sub hbr
        have e_set : (neg (W a) :: kept ka (W a) ((s.map W).erase (W a))).toFinset = (vb0 rest a z ka).toFinset := by
          unfold vb0; rw [hWz]; ext v
          cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
        rw [e_set]
        cases hcb : jf0 (Nat.sub r 1) k ch4s.length (ch4s.length + cuts.length) next_not.length
            bpM bpF (p9 (ch4s.map jg0)) (p9 cuts) perms (p9 next_not) rest a z true hs' with
        | none => rw [hcb] at htr; dsimp only at htr; cases htr
        | some hsA =>
          rw [hcb] at htr; dsimp only at htr
          cases ka
          · exact runBr htr
          · exact runBr hcb
      · intro hk_pos a' ha' b' hb' d hd ka kb hab fresh hprop hlen
        have hlt_k : Nat.blt 0 k = true := Nat.blt_eq.mpr hk_pos
        simp only [hlt_k, ite_true] at h
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
        have hac : a ≠ c := fun e => hab (by rw [e])
        have hn_b := hB hk_pos
        have runPair : ∀ {p1 p2 rest hs' hs_r o ja jb},
            (p1 :: p2 :: rest).Perm s →
            gf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
              bpM bpF (p9 (ch4s.map jg0)) (p9 cuts) perms (p9 next_bin) s p1 p2 [] rest hs' = some hs_r →
            o < 2 → W (nb o p1 p2) = bin d (W a) (W c) →
            p1 < 2 ^ 64 → p2 < 2 ^ 64 →
            dx0 r (W T) (k - 1) (kidW rest p1 p2 (nb o p1 p2) ja jb).toFinset := by
          intro p1 p2 rest hs' hs_r o ja jb hperm hpk ho2 hW hp1 hp2
          set z := nb o p1 p2
          have hnot0 : W z ≠ zero := hW.symm ▸ hprop.1
          have hnot1 : W z ≠ one := hW.symm ▸ hprop.2
          have hfz : W z ∉ s.map W := hW.symm ▸ fresh
          have hns := r8 hnot0 hnot1 hfz
          have ndp : ((p1 :: p2 :: rest).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
          simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
          have nk : (kidW rest p1 p2 z ja jb).Nodup := by
            have n1 := y9 jb (W p2) _ ndp.2.2 ndp.2.1
            have n2 : W p1 ∉ kept jb (W p2) (rest.map W) := by
              cases jb; exact ndp.1.2; simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
            refine List.nodup_cons.mpr ⟨?_, y9 ja _ _ n1 n2⟩
            intro hm; apply hfz
            have sub_s : W z ∈ (p1 :: p2 :: rest).map W := by
              rcases mem_kept hm with hh | hh
              · rw [hh]; exact List.mem_cons_self ..
              · rcases mem_kept hh with hh | hh
                · rw [hh]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hh)
            exact (hperm.map W).mem_iff.mp sub_s
          have sub : ∀ x ∈ p4 rest p1 p2 z ja jb, x < 2 ^ 64 := by
            intro x hx
            rcases mem_kidRaw hx with hxz | ⟨_, hxp1⟩ | ⟨_, hxp2⟩ | hx
            · rw [hxz]
              have la : Nat.land p1 p2 < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left hp1
              dsimp only [z, nb]
              rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl
              · exact la
              · exact Nat.or_lt_two_pow hp1 hp2
            · rw [hxp1]; exact hp1
            · rw [hxp2]; exact hp2
            · exact lt x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
          have runOp : ∀ {hsA hsB},
              bf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
                bpM bpF (p9 (ch4s.map jg0)) (p9 cuts) perms (p9 next_bin) s p1 p2 z [] rest hsA = some hsB →
              dx0 r (W T) (k - 1) (kidW rest p1 p2 z ja jb).toFinset := by
            intro hsA hsB hop
            unfold bf0 at hop
            simp only [hns, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hop
            cases h1' : hf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
                bpM bpF (p9 (ch4s.map jg0)) (p9 cuts) perms (p9 next_bin) rest p1 p2 z true true hsA with
            | none => rw [h1'] at hop; cases hop
            | some hs1 =>
              rw [h1'] at hop; dsimp only at hop
              cases h2' : hf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
                  bpM bpF (p9 (ch4s.map jg0)) (p9 cuts) perms (p9 next_bin) rest p1 p2 z true false hs1 with
              | none => rw [h2'] at hop; cases hop
              | some hs2 =>
                rw [h2'] at hop; dsimp only at hop
                cases h3' : hf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
                    bpM bpF (p9 (ch4s.map jg0)) (p9 cuts) perms (p9 next_bin) rest p1 p2 z false true hs2 with
                | none => rw [h3'] at hop; cases hop
                | some hs3 =>
                  rw [h3'] at hop; dsimp only at hop
                  rw [← p5]
                  cases ja <;> cases jb
                  · exact vf0 hTp hSepM hSepF hCh4 hCut hPerm hn_b (p7 nk) sub hop
                  · exact vf0 hTp hSepM hSepF hCh4 hCut hPerm hn_b (p7 nk) sub h3'
                  · exact vf0 hTp hSepM hSepF hCh4 hCut hPerm hn_b (p7 nk) sub h2'
                  · exact vf0 hTp hSepM hSepF hCh4 hCut hPerm hn_b (p7 nk) sub h1'
          unfold gf0 at hpk
          cases hr0 : bf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
              bpM bpF (p9 (ch4s.map jg0)) (p9 cuts) perms (p9 next_bin) s p1 p2 (Nat.land p1 p2) [] rest hs' with
          | none => rw [hr0] at hpk; cases hpk
          | some hs1 =>
            rw [hr0] at hpk; dsimp only at hpk
            rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl
            · have ez : z = Nat.land p1 p2 := rfl
              rw [ez] at runOp; exact runOp hr0
            · have ez : z = Nat.lor p1 p2 := rfl
              rw [ez] at runOp; exact runOp hpk
        have hpairs := qc0 s [] hs2 hs_out h a ham c hcm hac
        rcases hpairs with ⟨rest, hs', hs_r, hperm, hpk⟩ | ⟨rest, hs', hs_r, hperm, hpk⟩
        · rw [List.nil_append] at hperm
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm (rest.map W) := by
            have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have r_res := runPair (ja := ka) (jb := kb) hperm hpk hd (W_nb d a c) (lt a ham) (lt c hcm)
          have e : (c7 (s.map W) (W a) (W c) d ka kb).toFinset = (kidW rest a c (nb d a c) ka kb).toFinset := by
            unfold c7 kidW; rw [W_nb]; ext v
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
          rw [e]; exact r_res
        · rw [List.nil_append] at hperm
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm (rest.map W) := by
            have e := ((List.Perm.swap _ _ _).trans hperm).map W
            have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have hd2 : allowed false d := Or.inl hd
          have hfl : q0 d < 2 := by rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> decide
          have r_res := runPair (ja := kb) (jb := ka) hperm hpk hfl (by rw [W_nb]; exact (q1 hd2 _ _).symm) (lt c hcm) (lt a ham)
          have e : (c7 (s.map W) (W a) (W c) d ka kb).toFinset = (kidW rest c a (nb (q0 d) c a) kb ka).toFinset := by
            unfold c7 kidW; rw [W_nb, q1 hd2]; ext v
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
          rw [e]; exact r_res
theorem zc0 {r T Tp k : Nat} {R MTs_m XTs_m MTs_f XTs_f : List Nat} {bpM bpF : bb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)}
    {next_not next_bin : List (List Nat)}
    (hT : T < 2 ^ 64)
    (hTp : Nat.beq (g5 T) Tp = true)
    (hSepM : fb0 T MTs_m XTs_m bpM)
    (hSepF : fb0 T MTs_f XTs_f bpF)
    (hCh4 : ch4s.all (vg0 T) = true)
    (hCut : ∀ c ∈ cuts, CutP true R Tp c)
    (hPerm : perms.all (dz0 T) = true)
    (hN : 0 < r → qh0 (r - 1) T k next_not)
    (hB : 0 < k → qh0 r T (k - 1) next_bin) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    mf0 r T k ch4s.length (ch4s.length + cuts.length) next_not.length next_bin.length bpM bpF
      (p9 (ch4s.map jg0)) (p9 cuts) perms (p9 next_not) (p9 next_bin) Ws hs = true →
    qh0 r T k Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold mf0 at hl
    cases h1 : pf0 r T k ch4s.length (ch4s.length + cuts.length) next_not.length next_bin.length bpM bpF
        (p9 (ch4s.map jg0)) (p9 cuts) perms (p9 next_not) (p9 next_bin) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact kc0 hT hTp hSepM hSepF hCh4 hCut hPerm hN hB h1
      · exact zc0 hT hTp hSepM hSepF hCh4 hCut hPerm hN hB ss hs' hl st hst
def CfgR (T Tp : Nat) (R MTs_m XTs_m : List Nat) (bpM : bb0) (MTs_f XTs_f : List Nat) (bpF : bb0)
    (ch4s : List Ch4D) (cuts : List CutV) (perms : List (List Nat))
    (n0 n1 : Nat) (ch4ms : List (List Ch4M)) (cuts16 : List (List CutV)) : Prop :=
  T < 2 ^ 64 ∧ Nat.beq (g5 T) Tp = true ∧
  fb0 T MTs_m XTs_m bpM ∧ fb0 T MTs_f XTs_f bpF ∧
  ch4s.all (vg0 T) = true ∧ (∀ c ∈ cuts, CutP true R Tp c) ∧ perms.all (dz0 T) = true ∧
  n0 = ch4s.length ∧ n1 = ch4s.length + cuts.length ∧
  ch4ms = p9 (ch4s.map jg0) ∧ cuts16 = p9 cuts
theorem vc0 {T Tp : Nat} {R MTs_m XTs_m : List Nat} {bpM : bb0} {MTs_f XTs_f : List Nat} {bpF : bb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)} {n0 n1 : Nat}
    (hT : decide (T < 2 ^ 64) = true) (hTp : Nat.beq (g5 T) Tp = true)
    (hSM : gb0 T MTs_m XTs_m bpM = true)
    (hSF : gb0 T MTs_f XTs_f bpF = true)
    (hCh4 : ch4s.all (vg0 T) = true) (hCut : ∀ c ∈ cuts, CutP true R Tp c) (hPerm : perms.all (dz0 T) = true)
    (hn0 : n0 = ch4s.length) (hn1 : n1 = ch4s.length + cuts.length) :
    CfgR T Tp R MTs_m XTs_m bpM MTs_f XTs_f bpF ch4s cuts perms n0 n1 (p9 (ch4s.map jg0)) (p9 cuts) :=
  ⟨of_decide_eq_true hT, hTp, cb0 hSM, cb0 hSF, hCh4, hCut, hPerm, hn0, hn1, rfl, rfl⟩
theorem jc0 {r T Tp k n0 n1 nl_not nl_bin : Nat}
    {R MTs_m XTs_m : List Nat} {bpM : bb0} {MTs_f XTs_f : List Nat} {bpF : bb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)}
    {ch4ms : List (List Ch4M)} {cuts16 : List (List CutV)}
    {next_not next_bin Wpart : List (List Nat)} {nx_not nx_bin : List (List (List Nat))}
    (hs : List Nat)
    (hC : CfgR T Tp R MTs_m XTs_m bpM MTs_f XTs_f bpF ch4s cuts perms n0 n1 ch4ms cuts16)
    (hN : 0 < r → qh0 (r - 1) T k next_not)
    (hB : 0 < k → qh0 r T (k - 1) next_bin)
    (hn_not : nl_not = next_not.length) (hn_bin : nl_bin = next_bin.length)
    (hxn : nx_not = p9 next_not) (hxb : nx_bin = p9 next_bin)
    (h : mf0 r T k n0 n1 nl_not nl_bin bpM bpF ch4ms cuts16 perms nx_not nx_bin Wpart hs = true) :
    qh0 r T k Wpart := by
  obtain ⟨hT, hTp, hSM, hSF, hCh4, hCut, hPerm, e0, e1, ec, ecuts⟩ := hC
  subst e0 e1 ec ecuts hn_not hn_bin hxn hxb
  exact zc0 hT hTp hSM hSF hCh4 hCut hPerm hN hB Wpart hs h
theorem yc0 {r T K W'} (hI : qh0 r T K W')
    (h : W'.contains ([0, 1, 2, 3, 4, 5].map xN) = true) :
    dx0 r (W T) K (f5 [0, 1, 2, 3, 4, 5]).toFinset := by
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI ([0, 1, 2, 3, 4, 5].map xN) h
  simpa only [f5, List.map_map, Function.comp_def] using this
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := f5 [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem xc0 : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem hc0 (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← xc0, List.map_ofFn]; rfl
theorem bc0 : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
theorem gc0 (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (c6 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (c6 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (c6 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (c6 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (c6 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (c6 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (gc0 r)
  rw [he]; exact bc0 r
theorem fc0 (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem cc0 (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← v6, v8 _ _ _ (fun g hg => (h g hg).1), hc0]; rfl
def pc0 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem mc0 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pc0 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [gc0]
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
theorem rc0 (x : Fin 6 → Bool) :
    sample (pc0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [mc0]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem dc0 {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← rc0 x]
  change (C.wires (List.ofFn (sample (pc0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← cc0 C h C.output (pc0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', fc0]
theorem qp0 {T_raw : Nat} {E} (hB : f6 (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := f8 hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (cc0 C legal C.output r).trans ((computes (sample r)).trans (fc0 T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, q8 hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply q5; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := z9 (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := v5 (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [x8 b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact h8 run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem kp0 {u : Bool} {T L : Nat} {E} (hB : f6 T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (f8 hB).2.2.1
  have steps := x2 run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := y3 (g4 (f8 hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem zp0 (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem vp0 (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact zp0 g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma jp0 (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
private lemma yp0 (gs : List Gate)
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
private lemma xp0 (gs : List Gate) (h : gs.countP isNot = 1) :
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
private lemma bp0 (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma gp0 (p q : Nat) (hle : p &&& q = p) :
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
private lemma fp0 {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma cp0 (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
def pp0 (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma mp0 {T p0 p1 p2 p3 : Nat} (hnm : pp0 T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [pp0, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  by_contra hlt2
  have hle1 : C.gates.countP isNot ≤ 1 := by omega
  let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
  have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
    intro p hp
    rw [correct]; unfold fOf; have := bc0 ⟨p, hp⟩; simp only at this; rw [this]
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      vp0 C.gates (yp0 C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (gp0 p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  · have h1 : C.gates.countP isNot = 1 := by omega
    obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := xp0 C.gates h1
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
      vp0 pre (yp0 pre lgpre hpre) (x p0) (x p1) rfl (gp0 p0 p1 h01)
    have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
      vp0 pre (yp0 pre lgpre hpre) (x p1) (x p2) rfl (gp0 p1 p2 h12)
    have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
      vp0 pre (yp0 pre lgpre hpre) (x p2) (x p3) rfl (gp0 p2 p3 h23)
    have l01 : (preW p0).length = (preW p1).length := by
      dsimp only [preW, stepW]; rw [bp0, bp0]; simp only [x, List.length_ofFn]
    have l23 : (preW p2).length = (preW p3).length := by
      dsimp only [preW, stepW]; rw [bp0, bp0]; simp only [x, List.length_ofFn]
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        by_contra hv2t
        have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
        have := cp0 g hgop hpre12 h2t
        change gval p1 = true at this
        rw [hv1] at this; exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        by_contra hv3t
        have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
        have := cp0 g hgop hpre23 h3t
        change gval p2 = true at this
        rw [hv2] at this; exact Bool.noConfusion this
      have hstep23 := fp0 l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply vp0 post (yp0 post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
        rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := cp0 g hgop hpre01 hv1
      have hstep01 := fp0 l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply vp0 post (yp0 post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
        rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
theorem rp0 {T_raw Tp : Nat} {E} (hTp : Nat.beq (g5 T_raw) Tp = true)
    (hB : f6 Tp [0, 1, 2, 3, 4, 5] E = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    {r k : Nat} (hr : C.gates.countP isNot ≤ r) (hk : C.gates.countP (fun g => !isNot g) ≤ k)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    rx0 r (W T_raw) k theInputs.toFinset := by
  have b := f8 hB
  have hTpEq : (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) = Tp := Nat.eq_of_beq_eq_true hTp
  have hp_raw : proper (W T_raw) := by
    have hp_tp := b.2.2.2.2.2
    rw [← hTpEq] at hp_tp
    cases hb0 : T_raw.testBit 0
    · simp only [hb0, Bool.false_eq_true, ite_false] at hp_tp; exact hp_tp
    · simp only [hb0, ite_true] at hp_tp
      change proper (W (Nat.xor T_raw full)) at hp_tp
      rw [px0] at hp_tp
      exact k3 hp_tp
  have ess_raw : ∀ a ∈ f5 [0, 1, 2, 3, 4, 5], g2 (W T_raw) (f5 [0, 1, 2, 3, 4, 5]) a := by
    intro a ha
    obtain ⟨p, q, hdiff, hiso⟩ := b.2.2.2.2.1 a ha
    refine ⟨p, q, ?_, hiso⟩
    intro eq; apply hdiff
    rw [← hTpEq]
    cases hb0 : T_raw.testBit 0
    · simp only [hb0, Bool.false_eq_true, ite_false]; exact eq
    · simp only [hb0, ite_true]
      change bit p (W (Nat.xor T_raw full)) = bit q (W (Nat.xor T_raw full))
      rw [px0, bit_neg, bit_neg, eq]
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r' : Row := ⟨j, hj⟩
    exact (cc0 C legal C.output r').trans ((computes (sample r')).trans (fc0 T_raw r').symm)
  have hout : W T_raw ∈ execute C.gates theInputs := by
    cases h : (execute C.gates theInputs)[C.output]? with
    | none => exact False.elim (hp_raw.1 (by rw [← goalEq, List.getD_eq_getElem?_getD, h]; rfl))
    | some x =>
      have hx : W T_raw = x := by rw [← goalEq, List.getD_eq_getElem?_getD, h]; rfl
      rw [hx]; exact List.mem_of_getElem? h
  obtain ⟨S, hS, sub⟩ := kb0 C.gates theInputs legal hr hk hp_raw hout
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨p, q, hdiff, hiso⟩ := ess_raw a (List.mem_toFinset.mp ha)
      exact mh0 hS theInputs a sub p q hdiff hiso
  exact eq ▸ hS
theorem dp0 {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (g5 T) Tp = true)
    (hnm : pp0 T p0 p1 p2 p3 = true)
    (hB : f6 Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 3))
    (hr : dx0 2 (W T) (V - 3) theInputs.toFinset)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : f6 (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := mp0 hnm C legal correct
  have hsum := jp0 C.gates
  by_cases hn2 : C.gates.countP isNot = 2
  · exact hr (rp0 hTp hB C legal (by omega) (by omega) correct)
  · have h3 : 3 ≤ C.gates.countP isNot := by omega
    obtain ⟨k, hk, run⟩ := qp0 hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
    exact kp0 hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 3472328296227680304
def w1 : Nat := 11574427654092267680
def w2 : Nat := 14757395258967641292
def w3 : Nat := 17361641481138401520
def w4 : Nat := 12297829382473034410
def w5 : Nat := 18374966859414961920
def w6 : Nat := 723401728380766730
def w7 : Nat := 18229723555195321596
def w8 : Nat := 10127624197330734220
def w9 : Nat := 9838263505978427528
def w10 : Nat := 4919131752989213764
def w11 : Nat := 17294086455919964160
def w12 : Nat := 18442521884633399280
def w13 : Nat := 11577242446809702570
def w14 : Nat := 13892690936171643084
def w15 : Nat := 67555025218437360
def w16 : Nat := 868082074056920076
def w17 : Nat := 18226345803934399728
def w18 : Nat := 14699973487531969536
def w19 : Nat := 57421771435671756
def w20 : Nat := 6124988953138320640
def w21 : Nat := 13889313184910721216
def w22 : Nat := 225176545447116
def w23 : Nat := 18446742978492890880
def w24 : Nat := 18446462603027742720
def w25 : Nat := 5787213827046133840
def w26 : Nat := 3674993371882992384
def w27 : Nat := 3689292520605548544
def w28 : Nat := 1080880403494997760
def w29 : Nat := 18374686483949813760
def w30 : Nat := 17506321826814554866
def w31 : Nat := 12153149036796881064
def w32 : Nat := 2459565876494606882
def w33 : Nat := 18377781652132396810
def w34 : Nat := 12297828652328593920
def w35 : Nat := 18420003542893920160
def w36 : Nat := 18374967589559402410
def w37 : Nat := 45036683478958240
def w38 : Nat := 47851476196393130
def w39 : Nat := 18446463333172183210
def w40 : Nat := 730144440490
def w41 : Nat := 187647121205930
def w42 : Nat := 9838301035402668714
def w43 : Nat := 8607317116924941648
def w44 : Nat := 12297641735351828480
def w45 : Nat := 3691544363369431050
def w46 : Nat := 6147507294877799760
def w47 : Nat := 14757170082422194176
def w48 : Nat := 12295014589755599520
def w49 : Nat := 7378697629483820646
def w50 : Nat := 8606510212828919664
def w51 : Nat := 6172840429334713770
def w52 : Nat := 18422818335611355050
def w53 : Nat := 18085043209519168250
def w54 : Nat := 3673304496252531450
def w55 : Nat := 18445336677350834170
def w56 : Nat := 70369817935872250
def w57 : Nat := 18084767257870336000
def w58 : Nat := 70644695842880250
def w59 : Nat := 17364456273855836410
def w60 : Nat := 17361376567555522560
def w61 : Nat := 2814792717434890
def w62 : Nat := 17721934948970067440
def w63 : Nat := 13901135314323947754
def w64 : Nat := 1128731879691390890
def w65 : Nat := 17364192047467724970
def w66 : Nat := 6149008514797120170
def w67 : Nat := 6147694899049332720
def w68 : Nat := 13527593556008217258
def w69 : Nat := 18389322083230547712
def w70 : Nat := 768438411859724970
def w71 : Nat := 1148435428713435120
def w72 : Nat := 17940362863843014904
def w73 : Nat := 17216961135462248174
def w74 : Nat := 17651002172490708212
def w75 : Nat := 18446537661876225092
def w76 : Nat := 13527405908887011328
def w77 : Nat := 18082228416801733360
def w78 : Nat := 12249977906276641280
def w79 : Nat := 14468034567615334600
def w80 : Nat := 14719114078010526788
def w81 : Nat := 17316604797659443280
def w82 : Nat := 18398611856975790080
def w83 : Nat := 1085086035472220160
def w84 : Nat := 15914838024376868060
def w85 : Nat := 9857404096456984780
def w86 : Nat := 18397485201154441040
def w87 : Nat := 11596945995831746800
def w88 : Nat := 18446550907555369040
def w89 : Nat := 12321567108377804800
def w90 : Nat := 18085032171453214960
def w91 : Nat := 18446650250148948650
def w92 : Nat := 18446727516610621680
def w93 : Nat := 14757320200119158920
def w94 : Nat := 3689330050029789730
def w95 : Nat := 14757432788391882478
def w96 : Nat := 14757245141270676548
def w97 : Nat := 6148820867675914240
def w98 : Nat := 17723336826295808240
def w99 : Nat := 16927600444109941482
def w100 : Nat := 2497847057451721386
def w101 : Nat := 6076574518398440532
def w102 : Nat := 13455272147882261178
def w103 : Nat := 9847833801217706154
def w104 : Nat := 13889366167627297008
def w105 : Nat := 18062524867779689130
def w106 : Nat := 14754017507706719424
def w107 : Nat := 18442240478376099840
def w108 : Nat := 12320347724212513530
def w109 : Nat := 18084954904991541930
def w110 : Nat := 48038393173158570
def w111 : Nat := 18442505391958978800
def w112 : Nat := 18442520853841248000
def w113 : Nat := 67818908009165040
def w114 : Nat := 12297818344407081120
def w115 : Nat := 6148909172203540560
def w116 : Nat := 14757382013288497344
def w117 : Nat := 3689345503322124336
def w118 : Nat := 12297917687000660730
def w119 : Nat := 12297642465496268970
def w120 : Nat := 14757448241684217084
def w121 : Nat := 14757170958595522764
def w122 : Nat := 18446687779573189836
def w123 : Nat := 264913582878960
def w124 : Nat := 71776119077928960
def w125 : Nat := 14757395255531667456
def w126 : Nat := 18374873400926579200
def w127 : Nat := 3435973836
def w128 : Nat := 12297922840961417130
def w129 : Nat := 280375465148160
def w130 : Nat := 18446744069414584320
def w131 : Nat := 5764695485306654720
def w132 : Nat := 18446556061516125440
def w133 : Nat := 93458488382720
def w134 : Nat := 17149969068787297792
def w135 : Nat := 12250071364765024000
def w136 : Nat := 18374910784321932288
def w137 : Nat := 14700029562624999168
def w138 : Nat := 18422724877122972330
def w139 : Nat := 56294136361779
def w140 : Nat := 18014673391583296000
def w141 : Nat := 18764712138069
def w142 : Nat := 76848531290260821
def w143 : Nat := 17216886076613765802
def w144 : Nat := 60984240650103
def w145 : Nat := 14757451549668029235
def w146 : Nat := 18764712120593
def w147 : Nat := 17339123139398922400
def w148 : Nat := 19056769896789
def w149 : Nat := 18446687775278235648
def w150 : Nat := 17361640450346250240
def w151 : Nat := 14411517951947571
def w152 : Nat := 14757451553104003071
def w153 : Nat := 18446744069414597427
def w154 : Nat := 17294086662078394416
def w155 : Nat := 18374967078458294067
def w156 : Nat := 18085042865921784490
def w157 : Nat := 18446686903399861248
def w158 : Nat := 18084987160195942400
def w159 : Nat := 18014618416001894400
def w160 : Nat := 18070969245918886400
def w161 : Nat := 18446687779573137408
def w162 : Nat := 18014398513676288000
def w163 : Nat := 18085042135777344000
def w164 : Nat := 18446743708637331370
def w165 : Nat := 14411738713266636800
def w166 : Nat := 18062436906849446570
def w167 : Nat := 18446682505353349120
def w168 : Nat := 18446649520004508160
def w169 : Nat := 18216198479838769152
def w170 : Nat := 18062469746169399432
def w171 : Nat := 18216207860047345800
def w172 : Nat := 18080539541167078058
def w173 : Nat := 18062249259728240640
def w174 : Nat := 17361641137541017760
def w175 : Nat := 14450019894223751304
def w176 : Nat := 18446744072850558156
def w177 : Nat := 18062524863574179840
def w178 : Nat := 18374966855136706560
def w179 : Nat := 18446650245854003200
def w180 : Nat := 14699898720741263360
def w181 : Nat := 18374873396648345600
def w182 : Nat := 18446462598732840960
def w183 : Nat := 18216212545910341632
def w184 : Nat := 18446612720724707464
def w185 : Nat := 17361641000102064256
def w186 : Nat := 17216961131453612032
def w187 : Nat := 17216698429492559872
def w188 : Nat := 17149894301996591616
def w189 : Nat := 18446726485818470400
def w190 : Nat := 18374948167717285376
def w191 : Nat := 17216944720097239040
def w192 : Nat := 18446639212082995360
def w193 : Nat := 18374862405810298880
def w194 : Nat := 17005768118770900992
def w195 : Nat := 18419899089289257120
def w196 : Nat := 17216961134316923562
def w197 : Nat := 18070969245931993800
def w198 : Nat := 18432388626559008768
def w199 : Nat := 18446725304702468096
def w200 : Nat := 18432388630837264128
def w201 : Nat := 18446725308997413546
def w202 : Nat := 18014673387388928000
def w203 : Nat := 18446737480934686720
def w204 : Nat := 18446650248717314730
def w205 : Nat := 14738179901698377864
def w206 : Nat := 17197820544983690922
def w207 : Nat := 17207315197258934784
def w208 : Nat := 18446649518561733120
def w209 : Nat := 17216923606038006988
def w210 : Nat := 17149931685391944704
def w211 : Nat := 18062513142518968320
def w212 : Nat := 17197782431443897344
def w213 : Nat := 16861734294521965056
def w214 : Nat := 17149969067646429696
def w215 : Nat := 17348130476082130944
def w216 : Nat := 18432294880291105280
def w217 : Nat := 18216119899117103240
def w218 : Nat := 18216212550151634124
def w219 : Nat := 18446744073441177600
def w220 : Nat := 17197745778192984746
def w221 : Nat := 16927599439087593984
def w222 : Nat := 18302903767802116608
def w223 : Nat := 17357137537912598688
def w224 : Nat := 18369895542419290794
def w225 : Nat := 18446724286795196928
def w226 : Nat := 18014585430653053440
def w227 : Nat := 18445336333753450410
def w228 : Nat := 18446683089468901512
def w229 : Nat := 18446738211079127040
def w230 : Nat := 18369807581489048234
def w231 : Nat := 18374873399500515840
def w232 : Nat := 14467963923993233544
def w233 : Nat := 18374836017531226112
def w234 : Nat := 18446743562608443272
def w235 : Nat := 17908837185407744136
def w236 : Nat := 18413117198488340616
def w237 : Nat := 18446725308997431022
def w238 : Nat := 16141147358858633216
def w239 : Nat := 18446724286795214336
def w240 : Nat := 17216960113260031488
def w241 : Nat := 14757311369666396288
def w242 : Nat := 17050888365133589664
def w243 : Nat := 17072196900484849824
def w244 : Nat := 18432388630850633676
def w245 : Nat := 18422818334185269930
def w246 : Nat := 18446742978492825600
def w247 : Nat := 17207390840222969548
def w248 : Nat := 14757319616003606528
def w249 : Nat := 18446649515709562880
def w250 : Nat := 18422537230001766400
def w251 : Nat := 18422762114489437320
def w252 : Nat := 18446674533894045888
def w253 : Nat := 18446725016939654826
def w254 : Nat := 18432107379212156928
def w255 : Nat := 18432294880304474760
def w256 : Nat := 17361553176610775200
def w257 : Nat := 17361641477096079360
def w258 : Nat := 17293998494989721600
def w259 : Nat := 18446650250148904960
def w260 : Nat := 18062524867600773120
def w261 : Nat := 18374897590182395904
def w262 : Nat := 17197558131071778816
def w263 : Nat := 18226291996584102912
def w264 : Nat := 18432332555757604044
def w265 : Nat := 18441865175543753386
def w266 : Nat := 18374399485645093626
def w267 : Nat := 16204128072107073696
def w268 : Nat := 18441958634032136106
def w269 : Nat := 18422799643913678506
def w270 : Nat := 17294033679361818624
def w271 : Nat := 18215934597048041472
def w272 : Nat := 12297829379609722880

def s0_T : Nat := 10416984888683040912
def s0_R : LN := [0,1,2]
def s0_E : L3 := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : f6 s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List d5 := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, d6 true s0_R s0_T s := zNil
def s0_C : List (Nat × L3) := []
def s0_t : Tabs := (s0_C.map (pk0 true s0_Z),[],[[],[0]],[4,7],[0,3,5,6])
def s0_PM : LN := [16,128]
def s0_QM : LN := [1,8,32,64]
def s0_C16 := p9 s0_t.cuts
def s0_K16 := p9 (s0_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : zx0 true s0_R s0_T s0_E s0_t 0 0 15 2 4 16 17 255 s0_PM s0_QM s0_C16 s0_K16 := jx0 s0_B (mk0 s0_Z_ok (by decide)) (by decide +kernel)
def s0_P : LLN := [[0,3,2,1]]
def s0_d_1 : LLN := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : r5 true s0_T 1 s0_d_1 := yx0 (nl := 0) (nx := []) (fx0 s0_P 0 []) s0_cfg (r6 true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := p9 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : LLN := [[w1,w2,w3],[w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : r5 true s0_T 2 s0_d_2 := yx0 (nl := 1) (nx := s0_x_1) (fx0 s0_P 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := p9 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : LLN := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : r5 true s0_T 3 s0_d_3 := yx0 (nl := 2) (nx := s0_x_2) (fx0 s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := r9 s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 15204384342496301824
def s1_R : LN := [0,1,2,3]
def s1_E : L3 := [(0,12,13),(1,8,10),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : f6 s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List d5 := [(12297829382473034410,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_Z_ok : ∀ s ∈ s1_Z, d6 true s1_R s1_T s := rk0 (yq0 (w := 1) s1_B s0_B s0_L (by decide +kernel)) zNil
def s1_C : List (Nat × L3) := [(0,[])]
def s1_t : Tabs := (s1_C.map (pk0 true s1_Z),[],[],[8,9,12,14,15],[0,1,6,10,11,13])
def s1_PM : LN := [256,512,4096,16384,32768]
def s1_QM : LN := [1,2,64,1024,2048,8192]
def s1_C16 := p9 s1_t.cuts
def s1_K16 := p9 (s1_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : zx0 true s1_R s1_T s1_E s1_t 1 1 63 5 6 64 17043521 1073741823 s1_PM s1_QM s1_C16 s1_K16 := jx0 s1_B (mk0 s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_P : LLN := [[0]]
def s1_d_4 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : r5 true s1_T 4 s1_d_4 := yx0 (nl := 0) (nx := []) (fx0 s1_P 2 [2016]) s1_cfg (r6 true s1_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := r9 s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 17795682518166861558
def s2_R : LN := [0,1,2]
def s2_E : L3 := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : f6 s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List d5 := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, d6 true s2_R s2_T s := zNil
def s2_C : List (Nat × L3) := []
def s2_t : Tabs := (s2_C.map (pk0 true s2_Z),[],[[],[0]],[1,2,4,7],[0,3])
def s2_PM : LN := [2,4,16,128]
def s2_QM : LN := [1,8]
def s2_C16 := p9 s2_t.cuts
def s2_K16 := p9 (s2_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : zx0 true s2_R s2_T s2_E s2_t 0 0 3 4 2 4 85 255 s2_PM s2_QM s2_C16 s2_K16 := jx0 s2_B (mk0 s2_Z_ok (by decide)) (by decide +kernel)
def s2_P : LLN := [[0,2,1,3]]
def s2_d_1 : LLN := [[w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : r5 true s2_T 1 s2_d_1 := yx0 (nl := 0) (nx := []) (fx0 s2_P 0 []) s2_cfg (r6 true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := p9 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : LLN := [[w4,w3,w7],[w6,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : r5 true s2_T 2 s2_d_2 := yx0 (nl := 1) (nx := s2_x_1) (fx0 s2_P 2 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := p9 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : LLN := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : r5 true s2_T 3 s2_d_3 := yx0 (nl := 2) (nx := s2_x_2) (fx0 s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := r9 s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 16213206052424966400
def s3_R : LN := [0,1,2,3]
def s3_E : L3 := [(0,8,9),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : f6 s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List d5 := [(6148914691236517205,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_Z_ok : ∀ s ∈ s3_Z, d6 true s3_R s3_T s := rk0 (yq0 (w := 0) s3_B s0_B s0_L (by decide +kernel)) zNil
def s3_C : List (Nat × L3) := [(0,[])]
def s3_t : Tabs := (s3_C.map (pk0 true s3_Z),[],[],[8,13,14],[0,5,6,9,10,12])
def s3_PM : LN := [256,8192,16384]
def s3_QM : LN := [1,32,64,512,1024,4096]
def s3_C16 := p9 s3_t.cuts
def s3_K16 := p9 (s3_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : zx0 true s3_R s3_T s3_E s3_t 1 1 63 3 6 64 4161 262143 s3_PM s3_QM s3_C16 s3_K16 := jx0 s3_B (mk0 s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_P : LLN := [[0]]
def s3_d_4 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : r5 true s3_T 4 s3_d_4 := yx0 (nl := 0) (nx := []) (fx0 s3_P 2 [2272]) s3_cfg (r6 true s3_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := r9 s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 8970181431921507452
def s4_R : LN := [0,1,2]
def s4_E : L3 := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : f6 s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List d5 := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, d6 true s4_R s4_T s := zNil
def s4_C : List (Nat × L3) := []
def s4_t : Tabs := (s4_C.map (pk0 true s4_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
def s4_PM : LN := [4,8,16,32,64]
def s4_QM : LN := [1,2,128]
def s4_C16 := p9 s4_t.cuts
def s4_K16 := p9 (s4_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : zx0 true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := jx0 s4_B (mk0 s4_Z_ok (by decide)) (by decide +kernel)
def s4_P : LLN := [[0,2,3,1]]
def s4_d_1 : LLN := [[w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : r5 true s4_T 1 s4_d_1 := yx0 (nl := 0) (nx := []) (fx0 s4_P 0 []) s4_cfg (r6 true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := p9 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : LLN := [[w9,w2,w3],[w10,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : r5 true s4_T 2 s4_d_2 := yx0 (nl := 1) (nx := s4_x_1) (fx0 s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := p9 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : LLN := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : r5 true s4_T 3 s4_d_3 := yx0 (nl := 2) (nx := s4_x_2) (fx0 s4_P 4 [12321]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := r9 s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 9220135025229725684
def s5_R : LN := [0,1,2,3]
def s5_E : L3 := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : f6 s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List d5 := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[2,3,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_Z_ok : ∀ s ∈ s5_Z, d6 true s5_R s5_T s := rk0 (yq0 (w := 1) s5_B s4_B s4_L (by decide +kernel)) (rk0 (yq0 (w := 2) s5_B s0_B s0_L (by decide +kernel)) zNil)
def s5_C : List (Nat × L3) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (pk0 true s5_Z),[],[[],[2]],[2,4,7,8,11,12,13,14],[0,3,15])
def s5_PM : LN := [4,16,128,256,2048,4096,8192,16384]
def s5_QM : LN := [1,8,32768]
def s5_C16 := p9 s5_t.cuts
def s5_K16 := p9 (s5_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : zx0 true s5_R s5_T s5_E s5_t 2 2 7 8 3 8 2396745 16777215 s5_PM s5_QM s5_C16 s5_K16 := jx0 s5_B (mk0 s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_P : LLN := [[0,1,2,7,6,3,4]]
def s5_d_3 : LLN := [[w4,w2,w11,w12],[w13,w2,w3,w5],[w4,w14,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : r5 true s5_T 3 s5_d_3 := yx0 (nl := 0) (nx := []) (fx0 s5_P 0 []) s5_cfg (r6 true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := p9 s5_d_3
theorem s5_n_3 : 3 = s5_d_3.length := rfl
def s5_d_4 : LLN := [[w4,w2,w11,w3,w5],[w4,w2,w3,w5,w12],[w15,w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : r5 true s5_T 4 s5_d_4 := yx0 (nl := 3) (nx := s5_x_3) (fx0 s5_P 6 [3227682]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := p9 s5_d_4
theorem s5_n_4 : 3 = s5_d_4.length := rfl
def s5_d_5 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : r5 true s5_T 5 s5_d_5 := yx0 (nl := 3) (nx := s5_x_4) (fx0 s5_P 10 [59727393972240]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := r9 s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 6221254864074593878
def s6_R : LN := [0,1,2]
def s6_E : L3 := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : f6 s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List d5 := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, d6 true s6_R s6_T s := zNil
def s6_C : List (Nat × L3) := []
def s6_t : Tabs := (s6_C.map (pk0 true s6_Z),[],[[],[1]],[1,2,4],[0,3,5])
def s6_PM : LN := [2,4,16]
def s6_QM : LN := [1,8,32]
def s6_C16 := p9 s6_t.cuts
def s6_K16 := p9 (s6_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : zx0 true s6_R s6_T s6_E s6_t 0 0 7 3 3 8 73 511 s6_PM s6_QM s6_C16 s6_K16 := jx0 s6_B (mk0 s6_Z_ok (by decide)) (by decide +kernel)
def s6_P : LLN := [[0,3,1,2,5]]
def s6_d_1 : LLN := [[w4,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : r5 true s6_T 1 s6_d_1 := yx0 (nl := 0) (nx := []) (fx0 s6_P 0 []) s6_cfg (r6 true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := p9 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : LLN := [[w4,w2,w7],[w4,w7],[w16,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : r5 true s6_T 2 s6_d_2 := yx0 (nl := 1) (nx := s6_x_1) (fx0 s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := p9 s6_d_2
theorem s6_n_2 : 3 = s6_d_2.length := rfl
def s6_d_3 : LLN := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : r5 true s6_T 3 s6_d_3 := yx0 (nl := 3) (nx := s6_x_2) (fx0 s6_P 5 [274960]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := r9 s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 15625477333024561368
def s7_R : LN := [0,1,2]
def s7_E : L3 := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : f6 s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List d5 := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, d6 true s7_R s7_T s := zNil
def s7_C : List (Nat × L3) := []
def s7_t : Tabs := (s7_C.map (pk0 true s7_Z),[],[],[3,4,7],[1,2,5])
def s7_PM : LN := [8,16,128]
def s7_QM : LN := [2,4,32]
def s7_C16 := p9 s7_t.cuts
def s7_K16 := p9 (s7_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : zx0 true s7_R s7_T s7_E s7_t 0 0 7 3 3 8 73 511 s7_PM s7_QM s7_C16 s7_K16 := jx0 s7_B (mk0 s7_Z_ok (by decide)) (by decide +kernel)
def s7_P : LLN := []
def s7_d_2 : LLN := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : r5 true s7_T 2 s7_d_2 := yx0 (nl := 0) (nx := []) (fx0 s7_P 0 []) s7_cfg (r6 true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := r9 s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 8591873290698258236
def s8_R : LN := [0,1,2,3]
def s8_E : L3 := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : f6 s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List d5 := [(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(14757395258967641292,3,[3,0,2],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_Z_ok : ∀ s ∈ s8_Z, d6 true s8_R s8_T s := rk0 (yq0 (w := 1) s8_B s6_B s6_L (by decide +kernel)) (rk0 (yq0 (w := 0) s8_B s2_B s2_L (by decide +kernel)) (rk0 (yq0 (w := 0) s8_B s4_B s4_L (by decide +kernel)) (rk0 (yq0 (w := 2) s8_B s7_B s7_L (by decide +kernel)) zNil)))
def s8_C : List (Nat × L3) := [(0,[(1,1,2)]),(1,[(2,0,2),(1,1,2)]),(1,[]),(0,[]),(2,[]),(1,[(2,0,2)]),(1,[(1,1,2)]),(3,[])]
def s8_t : Tabs := (s8_C.map (pk0 true s8_Z),[],[[]],[2,3,4,5,8,9,10,12,14],[1,6,7,11,15])
def s8_PM : LN := [4,8,16,32,256,512,1024,4096,16384]
def s8_QM : LN := [2,64,128,2048,32768]
def s8_C16 := p9 s8_t.cuts
def s8_K16 := p9 (s8_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : zx0 true s8_R s8_T s8_E s8_t 8 8 31 9 5 32 1134979744801 35184372088831 s8_PM s8_QM s8_C16 s8_K16 := jx0 s8_B (mk0 s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_P : LLN := [[2,4,0,6,3,9,10,8,7,1,5]]
def s8_d_3 : LLN := [[w4,w2,w17,w5],[w4,w18,w2,w12],[w19,w4,w2,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : r5 true s8_T 3 s8_d_3 := yx0 (nl := 0) (nx := []) (fx0 s8_P 3 [2338]) s8_cfg (r6 true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := p9 s8_d_3
theorem s8_n_3 : 3 = s8_d_3.length := rfl
def s8_d_4 : LLN := [[w4,w18,w2,w3,w5],[w19,w4,w2,w3,w5],[w4,w2,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : r5 true s8_T 4 s8_d_4 := yx0 (nl := 3) (nx := s8_x_3) (fx0 s8_P 22 [2464368631300298560,1140003]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := p9 s8_d_4
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : r5 true s8_T 5 s8_d_5 := yx0 (nl := 3) (nx := s8_x_4) (fx0 s8_P 18 [1754277267231490784,69985]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := r9 s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 8391460049216894068
def s9_R : LN := [0,1,2]
def s9_E : L3 := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : f6 s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List d5 := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, d6 true s9_R s9_T s := zNil
def s9_C : List (Nat × L3) := []
def s9_t : Tabs := (s9_C.map (pk0 true s9_Z),[],[],[2,4,5,6],[0,7])
def s9_PM : LN := [4,16,32,64]
def s9_QM : LN := [1,128]
def s9_C16 := p9 s9_t.cuts
def s9_K16 := p9 (s9_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : zx0 true s9_R s9_T s9_E s9_t 0 0 3 4 2 4 85 255 s9_PM s9_QM s9_C16 s9_K16 := jx0 s9_B (mk0 s9_Z_ok (by decide)) (by decide +kernel)
def s9_P : LLN := []
def s9_d_2 : LLN := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : r5 true s9_T 2 s9_d_2 := yx0 (nl := 0) (nx := []) (fx0 s9_P 0 []) s9_cfg (r6 true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := r9 s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 15096296302146802048
def s10_R : LN := [0,1,2,3]
def s10_E : L3 := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : f6 s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List d5 := [(18374966859414961920,3,[2,1,0],true),(17361641481138401520,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ s ∈ s10_Z, d6 true s10_R s10_T s := rk0 (yq0 (w := 8) s10_B s9_B s9_L (by decide +kernel)) (rk0 (yq0 (w := 4) s10_B s7_B s7_L (by decide +kernel)) zNil)
def s10_C : List (Nat × L3) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (pk0 true s10_Z),[],[[]],[7,8,14],[0,3,5,6,9,10])
def s10_PM : LN := [128,256,16384]
def s10_QM : LN := [1,8,32,64,512,1024]
def s10_C16 := p9 s10_t.cuts
def s10_K16 := p9 (s10_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : zx0 true s10_R s10_T s10_E s10_t 2 2 63 3 6 64 4161 262143 s10_PM s10_QM s10_C16 s10_K16 := jx0 s10_B (mk0 s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_P : LLN := [[0,2,3,1]]
def s10_d_3 : LLN := [[w20,w4,w2,w3],[w4,w21,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : r5 true s10_T 3 s10_d_3 := yx0 (nl := 0) (nx := []) (fx0 s10_P 0 []) s10_cfg (r6 true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := p9 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : r5 true s10_T 4 s10_d_4 := yx0 (nl := 2) (nx := s10_x_3) (fx0 s10_P 4 [12816]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := r9 s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 9187189155728159708
def s11_R : LN := [0,1,2,3,4]
def s11_E : L3 := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : f6 s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List d5 := [(93823560602965,4,[1,3,2],false),(17361641481138401520,5,[3,4,1,0],true),(71777214294589695,6,[0,2,1,4],false),(12297829382473034410,6,[2,1,3,4],false),(723401728380766730,4,[1,3,4],false),(14699973487531969536,3,[0,2,4],false),(14757395258967641292,5,[4,2,0,3],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_Z_ok : ∀ s ∈ s11_Z, d6 true s11_R s11_T s := rk0 (yq0 (w := 0) s11_B s2_B s2_L (by decide +kernel)) (rk0 (yq0 (w := 4) s11_B s3_B s3_L (by decide +kernel)) (rk0 (yq0 (w := 0) s11_B s5_B s5_L (by decide +kernel)) (rk0 (yq0 (w := 1) s11_B s8_B s8_L (by decide +kernel)) (rk0 (yq0 (w := 1) s11_B s2_B s2_L (by decide +kernel)) (rk0 (yq0 (w := 10) s11_B s9_B s9_L (by decide +kernel)) (rk0 (yq0 (w := 2) s11_B s10_B s10_L (by decide +kernel)) zNil))))))
def s11_C : List (Nat × L3) := [(0,[]),(1,[(1,0,1)]),(2,[]),(3,[(2,1,3),(1,2,3)]),(4,[(2,0,2),(1,1,2)]),(5,[]),(4,[]),(3,[]),(2,[(0,0,1)]),(1,[]),(6,[]),(3,[(2,1,3)]),(4,[(2,0,2)]),(3,[(1,2,3)]),(4,[(1,1,2)])]
def s11_t : Tabs := (s11_C.map (pk0 true s11_Z),[],[[]],[2,4,7,8,13,14,16,18,19,21,22,26,29],[0,5,10,11,15,23,31])
def s11_PM : LN := [4,16,128,256,8192,16384,65536,262144,524288,2097152,4194304,67108864,536870912]
def s11_QM : LN := [1,32,1024,2048,32768,8388608,2147483648]
def s11_C16 := p9 s11_t.cuts
def s11_K16 := p9 (s11_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : zx0 true s11_R s11_T s11_E s11_t 15 15 127 13 7 128 (ofL [72624976668147841,16909320]) (ofL [1152921504606846975,2147483647]) s11_PM s11_QM s11_C16 s11_K16 := jx0 s11_B (mk0 s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_P : LLN := [[0,6,7,2,5,9,1,8,10,14,15,3,4,11,12,13],[16,17]]
def s11_d_5 : LLN := [[w22,w4,w2,w3,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : r5 true s11_T 5 s11_d_5 := yx0 (nl := 0) (nx := []) (fx0 s11_P 14 [4918406538029393408]) s11_cfg (r6 true s11_T 4) rfl rfl (by decide +kernel)
def s11_x_5 := p9 s11_d_5
theorem s11_n_5 : 1 = s11_d_5.length := rfl
def s11_d_6 : LLN := [[w1,w2,w3,w5,w24],[w22,w4,w2,w3,w5,w24],[w4,w2,w3,w24,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : r5 true s11_T 6 s11_d_6 := yx0 (nl := 1) (nx := s11_x_5) (fx0 s11_P 73 [1288063002244948449,5836667474473456958,593115183916008213,7592511213882327048,1688979793633430,53700969]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := p9 s11_d_6
theorem s11_n_6 : 3 = s11_d_6.length := rfl
def s11_d_7 : LLN := [[w4,w2,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : r5 true s11_T 7 s11_d_7 := yx0 (nl := 3) (nx := s11_x_6) (fx0 s11_P 29 [9231870527732359906,3941552463543603291,51]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 8 := r9 s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 15060266955363635456
def s12_R : LN := [0,1,2,3]
def s12_E : L3 := [(0,8,9),(1,8,10),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : f6 s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List d5 := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, d6 true s12_R s12_T s := zNil
def s12_C : List (Nat × L3) := []
def s12_t : Tabs := (s12_C.map (pk0 true s12_Z),[],[],[8,12,14,15],[0,6,9,10,13])
def s12_PM : LN := [256,4096,16384,32768]
def s12_QM : LN := [1,64,512,1024,8192]
def s12_C16 := p9 s12_t.cuts
def s12_K16 := p9 (s12_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : zx0 true s12_R s12_T s12_E s12_t 0 0 31 4 5 32 33825 1048575 s12_PM s12_QM s12_C16 s12_K16 := jx0 s12_B (mk0 s12_Z_ok (by decide)) (by decide +kernel)
def s12_P : LLN := []
def s12_d_3 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : r5 true s12_T 3 s12_d_3 := yx0 (nl := 0) (nx := []) (fx0 s12_P 0 []) s12_cfg (r6 true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := r9 s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 5998886239397237568
def s13_R : LN := [0,1,2,3]
def s13_E : L3 := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : f6 s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List d5 := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[2,0,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ s ∈ s13_Z, d6 true s13_R s13_T s := rk0 (yq0 (w := 0) s13_B s7_B s7_L (by decide +kernel)) (rk0 (yq0 (w := 8) s13_B s7_B s7_L (by decide +kernel)) zNil)
def s13_C : List (Nat × L3) := [(0,[]),(1,[])]
def s13_t : Tabs := (s13_C.map (pk0 true s13_Z),[],[[]],[6,9,12],[1,2,4,7,11,13])
def s13_PM : LN := [64,512,4096]
def s13_QM : LN := [2,4,16,128,2048,8192]
def s13_C16 := p9 s13_t.cuts
def s13_K16 := p9 (s13_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : zx0 true s13_R s13_T s13_E s13_t 2 2 63 3 6 64 4161 262143 s13_PM s13_QM s13_C16 s13_K16 := jx0 s13_B (mk0 s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_P : LLN := [[0,2,1,3]]
def s13_d_3 : LLN := [[w25,w2,w3,w5],[w26,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : r5 true s13_T 3 s13_d_3 := yx0 (nl := 0) (nx := []) (fx0 s13_P 0 []) s13_cfg (r6 true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := p9 s13_d_3
theorem s13_n_3 : 2 = s13_d_3.length := rfl
def s13_d_4 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : r5 true s13_T 4 s13_d_4 := yx0 (nl := 2) (nx := s13_x_3) (fx0 s13_P 4 [12816]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := r9 s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 9173972424663793488
def s14_R : LN := [0,1,2,3]
def s14_E : L3 := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : f6 s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List d5 := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, d6 true s14_R s14_T s := zNil
def s14_C : List (Nat × L3) := []
def s14_t : Tabs := (s14_C.map (pk0 true s14_Z),[],[],[4,6,8,10,12,13],[0,5,15])
def s14_PM : LN := [16,64,256,1024,4096,8192]
def s14_QM : LN := [1,32,32768]
def s14_C16 := p9 s14_t.cuts
def s14_K16 := p9 (s14_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : zx0 true s14_R s14_T s14_E s14_t 0 0 7 6 3 8 37449 262143 s14_PM s14_QM s14_C16 s14_K16 := jx0 s14_B (mk0 s14_Z_ok (by decide)) (by decide +kernel)
def s14_P : LLN := []
def s14_d_3 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : r5 true s14_T 3 s14_d_3 := yx0 (nl := 0) (nx := []) (fx0 s14_P 0 []) s14_cfg (r6 true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := r9 s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 6877942556193414224
def s15_R : LN := [0,1,2,3,4]
def s15_E : L3 := [(0,4,5),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : f6 s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List d5 := [(12297829382473034410,5,[2,1,3,4],false),(18446462603027742720,5,[3,2,0,1],true),(225176545447116,3,[0,2,3],false),(3689348814741910323,4,[0,3,2,4],false),(361700864190383365,3,[1,3,4],false),(723401728380766730,3,[1,3,4],false),(3674993371882992384,3,[0,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_Z_ok : ∀ s ∈ s15_Z, d6 true s15_R s15_T s := rk0 (yq0 (w := 1) s15_B s13_B s13_L (by decide +kernel)) (rk0 (yq0 (w := 16) s15_B s10_B s10_L (by decide +kernel)) (rk0 (yq0 (w := 2) s15_B s9_B s9_L (by decide +kernel)) (rk0 (yq0 (w := 0) s15_B s14_B s14_L (by decide +kernel)) (rk0 (yq0 (w := 0) s15_B s7_B s7_L (by decide +kernel)) (rk0 (yq0 (w := 1) s15_B s7_B s7_L (by decide +kernel)) (rk0 (yq0 (w := 8) s15_B s9_B s9_L (by decide +kernel)) zNil))))))
def s15_C : List (Nat × L3) := [(0,[]),(1,[(0,1,2)]),(2,[]),(3,[]),(0,[(3,1,3)]),(4,[]),(0,[(3,0,2)]),(1,[]),(5,[]),(6,[])]
def s15_t : Tabs := (s15_C.map (pk0 true s15_Z),[],[[]],[4,10,11,12,17,21,22,24,25,26,28],[3,5,8,9,18,23,29])
def s15_PM : LN := [16,1024,2048,4096,131072,2097152,4194304,16777216,33554432,67108864,268435456]
def s15_QM : LN := [8,32,256,512,262144,8388608,536870912]
def s15_C16 := p9 s15_t.cuts
def s15_K16 := p9 (s15_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : zx0 true s15_R s15_T s15_E s15_t 10 10 127 11 7 128 (ofL [72624976668147841,1032]) (ofL [1152921504606846975,131071]) s15_PM s15_QM s15_C16 s15_K16 := jx0 s15_B (mk0 s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_P : LLN := [[0,2,3,7,10,8,1,4,5,6,11,9,12]]
def s15_d_4 : LLN := [[w27,w1,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : r5 true s15_T 4 s15_d_4 := yx0 (nl := 0) (nx := []) (fx0 s15_P 0 []) s15_cfg (r6 true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := p9 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := rfl
def s15_d_5 : LLN := [[w1,w2,w3,w5,w24],[w27,w4,w2,w3,w5],[w28,w4,w2,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : r5 true s15_T 5 s15_d_5 := yx0 (nl := 1) (nx := s15_x_4) (fx0 s15_P 15 [684567078251873792]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := p9 s15_d_5
theorem s15_n_5 : 3 = s15_d_5.length := rfl
def s15_d_6 : LLN := [[w4,w2,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : r5 true s15_T 6 s15_d_6 := yx0 (nl := 3) (nx := s15_x_5) (fx0 s15_P 31 [2387225703803273952,1239353791734223409,307]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := r9 s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 9183926303432367184
def s16_R : LN := [0,1,2,3,4]
def s16_E : L3 := [(0,4,5),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : f6 s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List d5 := [(18374966859414961920,6,[0,2,1,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, d6 true s16_R s16_T s := rk0 (yq0 (w := 8) s16_B s5_B s5_L (by decide +kernel)) zNil
def s16_C : List (Nat × L3) := [(0,[])]
def s16_t : Tabs := (s16_C.map (pk0 true s16_Z),[],[],[4,10,12,15,16,21,22,24,26,27],[0,2,5,7,8,13,18,23,31])
def s16_PM : LN := [16,1024,4096,32768,65536,2097152,4194304,16777216,67108864,134217728]
def s16_QM : LN := [1,4,32,128,256,8192,262144,8388608,2147483648]
def s16_C16 := p9 s16_t.cuts
def s16_K16 := p9 (s16_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : zx0 true s16_R s16_T s16_E s16_t 1 1 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s16_PM s16_QM s16_C16 s16_K16 := jx0 s16_B (mk0 s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_P : LLN := [[0]]
def s16_d_6 : LLN := [[w4,w2,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : r5 true s16_T 6 s16_d_6 := yx0 (nl := 0) (nx := []) (fx0 s16_P 2 [110560]) s16_cfg (r6 true s16_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := r9 s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 15336116641672254676
def s17_R : LN := [0,1,2]
def s17_E : L3 := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : f6 s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List d5 := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, d6 true s17_R s17_T s := zNil
def s17_C : List (Nat × L3) := []
def s17_t : Tabs := (s17_C.map (pk0 true s17_Z),[],[],[2,4,7],[0,3,5])
def s17_PM : LN := [4,16,128]
def s17_QM : LN := [1,8,32]
def s17_C16 := p9 s17_t.cuts
def s17_K16 := p9 (s17_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : zx0 true s17_R s17_T s17_E s17_t 0 0 7 3 3 8 73 511 s17_PM s17_QM s17_C16 s17_K16 := jx0 s17_B (mk0 s17_Z_ok (by decide)) (by decide +kernel)
def s17_P : LLN := []
def s17_d_3 : LLN := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : r5 true s17_T 3 s17_d_3 := yx0 (nl := 0) (nx := []) (fx0 s17_P 0 []) s17_cfg (r6 true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := r9 s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 8453385489000461648
def s18_R : LN := [0,1,2,3]
def s18_E : L3 := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : f6 s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List d5 := [(3689348814741910323,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_Z_ok : ∀ s ∈ s18_Z, d6 true s18_R s18_T s := rk0 (yq0 (w := 0) s18_B s17_B s17_L (by decide +kernel)) zNil
def s18_C : List (Nat × L3) := [(0,[])]
def s18_t : Tabs := (s18_C.map (pk0 true s18_Z),[],[],[4,6,8,10,13,14],[0,2,5,9,15])
def s18_PM : LN := [16,64,256,1024,8192,16384]
def s18_QM : LN := [1,4,32,512,32768]
def s18_C16 := p9 s18_t.cuts
def s18_K16 := p9 (s18_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : zx0 true s18_R s18_T s18_E s18_t 1 1 31 6 5 32 34636833 1073741823 s18_PM s18_QM s18_C16 s18_K16 := jx0 s18_B (mk0 s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_P : LLN := [[0]]
def s18_d_4 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : r5 true s18_T 4 s18_d_4 := yx0 (nl := 0) (nx := []) (fx0 s18_P 2 [992]) s18_cfg (r6 true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := r9 s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 9184375866249278768
def s19_R : LN := [0,1,2,3,4]
def s19_E : L3 := [(0,8,9),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : f6 s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List d5 := [(12249977906276641280,3,[1,2,4],false),(14757395258967641292,5,[0,2,3,4],false),(868082074056920076,4,[0,3,4],false),(12297641735351828480,3,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_Z_ok : ∀ s ∈ s19_Z, d6 true s19_R s19_T s := rk0 (yq0 (w := 9) s19_B s9_B s9_L (by decide +kernel)) (rk0 (yq0 (w := 2) s19_B s18_B s18_L (by decide +kernel)) (rk0 (yq0 (w := 2) s19_B s17_B s17_L (by decide +kernel)) (rk0 (yq0 (w := 17) s19_B s9_B s9_L (by decide +kernel)) zNil)))
def s19_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s19_t : Tabs := (s19_C.map (pk0 true s19_Z),[],[[]],[4,8,13,14,16,21,22,25,27,29,30],[0,6,9,15,17,23,31])
def s19_PM : LN := [16,256,8192,16384,65536,2097152,4194304,33554432,134217728,536870912,1073741824]
def s19_QM : LN := [1,64,512,32768,131072,8388608,2147483648]
def s19_C16 := p9 s19_t.cuts
def s19_K16 := p9 (s19_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : zx0 true s19_R s19_T s19_E s19_t 4 4 127 11 7 128 (ofL [72624976668147841,1032]) (ofL [1152921504606846975,131071]) s19_PM s19_QM s19_C16 s19_K16 := jx0 s19_B (mk0 s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_P : LLN := [[1,2,0,3,4]]
def s19_d_5 : LLN := [[w4,w2,w3,w29,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : r5 true s19_T 5 s19_d_5 := yx0 (nl := 0) (nx := []) (fx0 s19_P 1 [2]) s19_cfg (r6 true s19_T 4) rfl rfl (by decide +kernel)
def s19_x_5 := p9 s19_d_5
theorem s19_n_5 : 1 = s19_d_5.length := rfl
def s19_d_6 : LLN := [[w4,w2,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : r5 true s19_T 6 s19_d_6 := yx0 (nl := 1) (nx := s19_x_5) (fx0 s19_P 20 [72675733819757024,9433375134]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := r9 s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 6365935209750747224
def s20_R : LN := [0,1,2]
def s20_E : L3 := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B : f6 s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List d5 := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, d6 true s20_R s20_T s := zNil
def s20_C : List (Nat × L3) := []
def s20_t : Tabs := (s20_C.map (pk0 true s20_Z),[],[[]],[3,4,6],[0,1,2,5,7])
def s20_PM : LN := [8,16,64]
def s20_QM : LN := [1,2,4,32,128]
def s20_C16 := p9 s20_t.cuts
def s20_K16 := p9 (s20_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : zx0 true s20_R s20_T s20_E s20_t 0 0 31 3 5 32 1057 32767 s20_PM s20_QM s20_C16 s20_K16 := jx0 s20_B (mk0 s20_Z_ok (by decide)) (by decide +kernel)
def s20_P : LLN := [[0,1,2,3]]
def s20_d_1 : LLN := [[w4,w30],[w31,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_1 : r5 true s20_T 1 s20_d_1 := yx0 (nl := 0) (nx := []) (fx0 s20_P 0 []) s20_cfg (r6 true s20_T 0) rfl rfl (by decide +kernel)
def s20_x_1 := p9 s20_d_1
theorem s20_n_1 : 2 = s20_d_1.length := rfl
def s20_d_2 : LLN := [[w9,w4,w3],[w32,w4,w3],[w4,w3,w7],[w16,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : r5 true s20_T 2 s20_d_2 := yx0 (nl := 2) (nx := s20_x_1) (fx0 s20_P 2 [16]) s20_cfg s20_l_1 s20_n_1 rfl (by decide +kernel)
def s20_x_2 := p9 s20_d_2
theorem s20_n_2 : 4 = s20_d_2.length := rfl
def s20_d_3 : LLN := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : r5 true s20_T 3 s20_d_3 := yx0 (nl := 4) (nx := s20_x_2) (fx0 s20_P 4 [12816]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := r9 s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 18255619648195722584
def s21_R : LN := [0,1,2,3]
def s21_E : L3 := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : f6 s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List d5 := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(71777214294589695,4,[0,1,2],false),(1085102592571150095,3,[0,1,3],false),(12297829382473034410,3,[2,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ s ∈ s21_Z, d6 true s21_R s21_T s := rk0 (yq0 (w := 0) s21_B s17_B s17_L (by decide +kernel)) (rk0 (yq0 (w := 2) s21_B s2_B s2_L (by decide +kernel)) (rk0 (yq0 (w := 0) s21_B s20_B s20_L (by decide +kernel)) (rk0 (yq0 (w := 0) s21_B s7_B s7_L (by decide +kernel)) (rk0 (yq0 (w := 1) s21_B s7_B s7_L (by decide +kernel)) zNil))))
def s21_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s21_t : Tabs := (s21_C.map (pk0 true s21_Z),[],[[]],[3,6,8,10,11,13,15],[0,1,2,5,7,9])
def s21_PM : LN := [8,64,256,1024,2048,8192,32768]
def s21_QM : LN := [1,2,4,32,128,512]
def s21_C16 := p9 s21_t.cuts
def s21_K16 := p9 (s21_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : zx0 true s21_R s21_T s21_E s21_t 5 5 63 7 6 64 69810262081 4398046511103 s21_PM s21_QM s21_C16 s21_K16 := jx0 s21_B (mk0 s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_P : LLN := [[0,2,3,1,4,5]]
def s21_d_3 : LLN := [[w4,w2,w3,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : r5 true s21_T 3 s21_d_3 := yx0 (nl := 0) (nx := []) (fx0 s21_P 0 []) s21_cfg (r6 true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := p9 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
def s21_d_4 : LLN := [[w6,w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : r5 true s21_T 4 s21_d_4 := yx0 (nl := 1) (nx := s21_x_3) (fx0 s21_P 5 [136496]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := p9 s21_d_4
theorem s21_n_4 : 1 = s21_d_4.length := rfl
def s21_d_5 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : r5 true s21_T 5 s21_d_5 := yx0 (nl := 1) (nx := s21_x_4) (fx0 s21_P 21 [3459912482680746464,18949344]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := r9 s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 8340793780303066048
def s22_R : LN := [0,1,2,3]
def s22_E : L3 := [(0,14,15),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : f6 s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List d5 := [(17361641481138401520,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_Z_ok : ∀ s ∈ s22_Z, d6 true s22_R s22_T s := rk0 (yq0 (w := 4) s22_B s4_B s4_L (by decide +kernel)) zNil
def s22_C : List (Nat × L3) := [(0,[])]
def s22_t : Tabs := (s22_C.map (pk0 true s22_Z),[],[],[6,7,8,12,13,14],[0,2,3,4,10,15])
def s22_PM : LN := [64,128,256,4096,8192,16384]
def s22_QM : LN := [1,4,8,16,1024,32768]
def s22_C16 := p9 s22_t.cuts
def s22_K16 := p9 (s22_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : zx0 true s22_R s22_T s22_E s22_t 1 1 63 6 6 64 1090785345 68719476735 s22_PM s22_QM s22_C16 s22_K16 := jx0 s22_B (mk0 s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_P : LLN := [[0]]
def s22_d_4 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : r5 true s22_T 4 s22_d_4 := yx0 (nl := 0) (nx := []) (fx0 s22_P 2 [1504]) s22_cfg (r6 true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := r9 s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 8607880410475877792
def s23_R : LN := [0,1,2,3,4]
def s23_E : L3 := [(0,4,5),(1,21,23),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : f6 s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List d5 := [(57421771435671756,4,[0,2,4],false),(3689348814741910323,6,[0,2,3,4],false),(12297829382473034410,5,[1,3,4,2],false),(71777214294589695,5,[1,0,2,4],false),(17361641481138401520,6,[1,0,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(56294136361779,4,[0,2,3],false),(67555025218437360,4,[1,0,4],false),(225176545447116,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ s ∈ s23_Z, d6 true s23_R s23_T s := rk0 (yq0 (w := 2) s23_B s20_B s20_L (by decide +kernel)) (rk0 (yq0 (w := 0) s23_B s21_B s21_L (by decide +kernel)) (rk0 (yq0 (w := 1) s23_B s13_B s13_L (by decide +kernel)) (rk0 (yq0 (w := 0) s23_B s22_B s22_L (by decide +kernel)) (rk0 (yq0 (w := 4) s23_B s8_B s8_L (by decide +kernel)) (rk0 (yq0 (w := 0) s23_B s18_B s18_L (by decide +kernel)) (rk0 (yq0 (w := 0) s23_B s20_B s20_L (by decide +kernel)) (rk0 (yq0 (w := 4) s23_B s4_B s4_L (by decide +kernel)) (rk0 (yq0 (w := 2) s23_B s20_B s20_L (by decide +kernel)) zNil))))))))
def s23_C : List (Nat × L3) := [(0,[(0,0,1)]),(1,[(0,0,1),(1,4,2)]),(2,[(1,1,3)]),(3,[(0,1,2)]),(4,[]),(5,[]),(6,[(0,0,1)]),(2,[(3,0,2)]),(1,[(0,0,1)]),(4,[(3,0,3)]),(2,[]),(7,[]),(1,[(2,0,2),(1,4,3)]),(1,[]),(0,[]),(1,[(2,1,2)]),(3,[]),(4,[(2,1,3),(1,2,3)]),(6,[]),(4,[(3,0,3),(3,4,1)]),(4,[(3,0,1)]),(3,[(3,0,1)]),(1,[(2,0,2)]),(8,[]),(4,[(2,1,3)]),(6,[(2,1,2)]),(2,[(3,1,3)]),(4,[(1,2,3)])]
def s23_t : Tabs := (s23_C.map (pk0 true s23_Z),[],[[]],[5,7,8,14,16,18,21,22,25,26,29],[0,2,3,4,6,9,13,15,17,23,27])
def s23_PM : LN := [32,128,256,16384,65536,262144,2097152,4194304,33554432,67108864,536870912]
def s23_QM : LN := [1,4,8,16,64,512,8192,32768,131072,8388608,134217728]
def s23_C16 := p9 s23_t.cuts
def s23_K16 := p9 (s23_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : zx0 true s23_R s23_T s23_E s23_t 28 28 2047 11 11 2048 (ofL [36046397799139329,1126449931223104]) (ofL [1152921504606846975,1152921504606846975,1]) s23_PM s23_QM s23_C16 s23_K16 := jx0 s23_B (mk0 s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_P : LLN := [[18,10,14,16,13,4,5,8,20,0,3,7,28,11,29,30],[9,33,1,2,6,15,21,34,19,31,32,36,37,25,12,17],[22,23,35,24,38,26,39,27]]
def s23_d_3 : LLN := [[w34,w2,w35,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : r5 true s23_T 3 s23_d_3 := yx0 (nl := 0) (nx := []) (fx0 s23_P 0 []) s23_cfg (r6 true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := p9 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
def s23_d_4 : LLN := [[w4,w2,w35,w24,w23],[w1,w34,w2,w5,w24],[w15,w4,w2,w36,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : r5 true s23_T 4 s23_d_4 := yx0 (nl := 1) (nx := s23_x_3) (fx0 s23_P 3 [112923]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := p9 s23_d_4
theorem s23_n_4 : 3 = s23_d_4.length := rfl
def s23_d_5 : LLN := [[w4,w2,w5,w35,w24],[w27,w1,w4,w5,w24],[w1,w4,w2,w5,w24,w23],[w37,w38,w4,w2,w5,w24],[w4,w2,w3,w5,w24,w39],[w40,w4,w2,w3,w5,w24],[w38,w4,w2,w3,w24,w23],[w4,w2,w3,w5,w36,w24],[w41,w15,w4,w2,w5,w24],[w41,w4,w2,w3,w5,w23],[w42,w4,w3,w5,w24],[w34,w4,w2,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : r5 true s23_T 5 s23_d_5 := yx0 (nl := 3) (nx := s23_x_4) (fx0 s23_P 71 [12212521619678727035,11028008679400776118,10028207371826870713,2644194808714110012,16191636949501692843,12844303658131504560,3]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := p9 s23_d_5
theorem s23_n_5 : 12 = s23_d_5.length := rfl
def s23_d_6 : LLN := [[w32,w4,w3,w5,w24],[w1,w4,w2,w5,w24],[w38,w4,w2,w3,w5,w24],[w41,w4,w2,w3,w5,w24],[w27,w4,w3,w5,w24],[w15,w4,w2,w5,w24],[w4,w2,w3,w5,w24,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : r5 true s23_T 6 s23_d_6 := yx0 (nl := 12) (nx := s23_x_5) (fx0 s23_P 208 [2450163955132171332,2308236105373966592,11989064489524089019,13424003120275263974,6137093950690968377,3680318376371749654,146019611953017436,4473037036140717120,14114312072393134352,13092161709760863753,2585134501325578421,16597262033572749312,913153332646947617,2314342108118508332,1635294968370375499,3108051108134772784,3472331617129938115,3]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := p9 s23_d_6
theorem s23_n_6 : 7 = s23_d_6.length := rfl
def s23_d_7 : LLN := [[w4,w2,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : r5 true s23_T 7 s23_d_7 := yx0 (nl := 7) (nx := s23_x_6) (fx0 s23_P 28 [5409700922274197988,7718712067655381251,63648485]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := r9 s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 8607636129915893620
def s24_R : LN := [0,1,2,3]
def s24_E : L3 := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : f6 s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List d5 := [(1085102592571150095,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ s ∈ s24_Z, d6 true s24_R s24_T s := rk0 (yq0 (w := 0) s24_B s9_B s9_L (by decide +kernel)) zNil
def s24_C : List (Nat × L3) := [(0,[])]
def s24_t : Tabs := (s24_C.map (pk0 true s24_Z),[],[],[2,4,5,8,9],[0,1,3,7])
def s24_PM : LN := [4,16,32,256,512]
def s24_QM : LN := [1,2,8,128]
def s24_C16 := p9 s24_t.cuts
def s24_K16 := p9 (s24_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : zx0 true s24_R s24_T s24_E s24_t 1 1 15 5 4 16 69905 1048575 s24_PM s24_QM s24_C16 s24_K16 := jx0 s24_B (mk0 s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_P : LLN := [[0]]
def s24_d_3 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : r5 true s24_T 3 s24_d_3 := yx0 (nl := 0) (nx := []) (fx0 s24_P 1 [0]) s24_cfg (r6 true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := r9 s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 9024225452096257340
def s25_R : LN := [0,1,2,3]
def s25_E : L3 := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : f6 s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List d5 := [(6148914691236517205,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ s ∈ s25_Z, d6 true s25_R s25_T s := rk0 (yq0 (w := 0) s25_B s2_B s2_L (by decide +kernel)) zNil
def s25_C : List (Nat × L3) := [(0,[])]
def s25_t : Tabs := (s25_C.map (pk0 true s25_Z),[],[],[2,4,8,11,13,14],[0,6,9,15])
def s25_PM : LN := [4,16,256,2048,8192,16384]
def s25_QM : LN := [1,64,512,32768]
def s25_C16 := p9 s25_t.cuts
def s25_K16 := p9 (s25_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : zx0 true s25_R s25_T s25_E s25_t 1 1 15 6 4 16 1118481 16777215 s25_PM s25_QM s25_C16 s25_K16 := jx0 s25_B (mk0 s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_P : LLN := [[0]]
def s25_d_4 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : r5 true s25_T 4 s25_d_4 := yx0 (nl := 0) (nx := []) (fx0 s25_P 2 [736]) s25_cfg (r6 true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := r9 s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 18399737035328388952
def s26_R : LN := [0,1,2,3]
def s26_E : L3 := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : f6 s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List d5 := [(14757395258967641292,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_Z_ok : ∀ s ∈ s26_Z, d6 true s26_R s26_T s := rk0 (yq0 (w := 2) s26_B s2_B s2_L (by decide +kernel)) zNil
def s26_C : List (Nat × L3) := [(0,[])]
def s26_t : Tabs := (s26_C.map (pk0 true s26_Z),[],[],[3,4,6,9,10,15],[0,1,2,5,7])
def s26_PM : LN := [8,16,64,512,1024,32768]
def s26_QM : LN := [1,2,4,32,128]
def s26_C16 := p9 s26_t.cuts
def s26_K16 := p9 (s26_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : zx0 true s26_R s26_T s26_E s26_t 1 1 31 6 5 32 34636833 1073741823 s26_PM s26_QM s26_C16 s26_K16 := jx0 s26_B (mk0 s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_P : LLN := [[0]]
def s26_d_4 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : r5 true s26_T 4 s26_d_4 := yx0 (nl := 0) (nx := []) (fx0 s26_P 2 [2016]) s26_cfg (r6 true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := r9 s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 6149759129051747672
def s27_R : LN := [0,1,2,3]
def s27_E : L3 := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : f6 s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List d5 := [(14757395258967641292,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_Z_ok : ∀ s ∈ s27_Z, d6 true s27_R s27_T s := rk0 (yq0 (w := 2) s27_B s6_B s6_L (by decide +kernel)) zNil
def s27_C : List (Nat × L3) := [(0,[])]
def s27_t : Tabs := (s27_C.map (pk0 true s27_Z),[],[],[3,4,6,8,10],[0,1,2,5,7,11])
def s27_PM : LN := [8,16,64,256,1024]
def s27_QM : LN := [1,2,4,32,128,2048]
def s27_C16 := p9 s27_t.cuts
def s27_K16 := p9 (s27_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : zx0 true s27_R s27_T s27_E s27_t 1 1 63 5 6 64 17043521 1073741823 s27_PM s27_QM s27_C16 s27_K16 := jx0 s27_B (mk0 s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_P : LLN := [[0]]
def s27_d_4 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : r5 true s27_T 4 s27_d_4 := yx0 (nl := 0) (nx := []) (fx0 s27_P 2 [2272]) s27_cfg (r6 true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := r9 s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 18444210760263860214
def s28_R : LN := [0,1,2,3]
def s28_E : L3 := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : f6 s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List d5 := [(1085102592571150095,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_Z_ok : ∀ s ∈ s28_Z, d6 true s28_R s28_T s := rk0 (yq0 (w := 0) s28_B s2_B s2_L (by decide +kernel)) zNil
def s28_C : List (Nat × L3) := [(0,[])]
def s28_t : Tabs := (s28_C.map (pk0 true s28_Z),[],[],[1,2,4,7,8,11],[0,3])
def s28_PM : LN := [2,4,16,128,256,2048]
def s28_QM : LN := [1,8]
def s28_C16 := p9 s28_t.cuts
def s28_K16 := p9 (s28_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : zx0 true s28_R s28_T s28_E s28_t 1 1 3 6 2 4 1365 4095 s28_PM s28_QM s28_C16 s28_K16 := jx0 s28_B (mk0 s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_P : LLN := [[0]]
def s28_d_4 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : r5 true s28_T 4 s28_d_4 := yx0 (nl := 0) (nx := []) (fx0 s28_P 2 [2784]) s28_cfg (r6 true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := r9 s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 18434640465024581588
def s29_R : LN := [0,1,2,3]
def s29_E : L3 := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : f6 s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List d5 := [(71777214294589695,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_Z_ok : ∀ s ∈ s29_Z, d6 true s29_R s29_T s := rk0 (yq0 (w := 0) s29_B s17_B s17_L (by decide +kernel)) zNil
def s29_C : List (Nat × L3) := [(0,[])]
def s29_t : Tabs := (s29_C.map (pk0 true s29_Z),[],[],[2,4,7,8,11,13],[0,3,5])
def s29_PM : LN := [4,16,128,256,2048,8192]
def s29_QM : LN := [1,8,32]
def s29_C16 := p9 s29_t.cuts
def s29_K16 := p9 (s29_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : zx0 true s29_R s29_T s29_E s29_t 1 1 7 6 3 8 37449 262143 s29_PM s29_QM s29_C16 s29_K16 := jx0 s29_B (mk0 s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_P : LLN := [[0]]
def s29_d_4 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : r5 true s29_T 4 s29_d_4 := yx0 (nl := 0) (nx := []) (fx0 s29_P 2 [992]) s29_cfg (r6 true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := r9 s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 18435766382111555544
def s30_R : LN := [0,1,2,3]
def s30_E : L3 := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : f6 s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List d5 := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, d6 true s30_R s30_T s := zNil
def s30_C : List (Nat × L3) := []
def s30_t : Tabs := (s30_C.map (pk0 true s30_Z),[],[],[3,4,8,9],[0,1,2,5])
def s30_PM : LN := [8,16,256,512]
def s30_QM : LN := [1,2,4,32]
def s30_C16 := p9 s30_t.cuts
def s30_K16 := p9 (s30_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : zx0 true s30_R s30_T s30_E s30_t 0 0 15 4 4 16 4369 65535 s30_PM s30_QM s30_C16 s30_K16 := jx0 s30_B (mk0 s30_Z_ok (by decide)) (by decide +kernel)
def s30_P : LLN := []
def s30_d_3 : LLN := [[w4,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : r5 true s30_T 3 s30_d_3 := yx0 (nl := 0) (nx := []) (fx0 s30_P 0 []) s30_cfg (r6 true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := r9 s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 9187304003153681488
def s31_R : LN := [0,1,2,3,4]
def s31_E : L3 := [(0,4,5),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : f6 s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List d5 := [(18374966859414961920,6,[0,2,1,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_Z_ok : ∀ s ∈ s31_Z, d6 true s31_R s31_T s := rk0 (yq0 (w := 8) s31_B s5_B s5_L (by decide +kernel)) zNil
def s31_C : List (Nat × L3) := [(0,[])]
def s31_t : Tabs := (s31_C.map (pk0 true s31_Z),[],[],[4,10,12,15,16,19,21,22,27],[0,2,5,7,8,13,23,31])
def s31_PM : LN := [16,1024,4096,32768,65536,524288,2097152,4194304,134217728]
def s31_QM : LN := [1,4,32,128,256,8192,8388608,2147483648]
def s31_C16 := p9 s31_t.cuts
def s31_K16 := p9 (s31_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : zx0 true s31_R s31_T s31_E s31_t 1 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s31_PM s31_QM s31_C16 s31_K16 := jx0 s31_B (mk0 s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_P : LLN := [[0]]
def s31_d_6 : LLN := [[w4,w2,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : r5 true s31_T 6 s31_d_6 := yx0 (nl := 0) (nx := []) (fx0 s31_P 2 [118752]) s31_cfg (r6 true s31_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := r9 s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 8609744838599636304
def s32_R : LN := [0,1,2,3,4]
def s32_E : L3 := [(0,4,5),(1,16,18),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : f6 s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List d5 := [(14757170082422194176,4,[0,2,3],false),(3689348814741910323,5,[0,2,3,4],false),(71776119077928960,4,[0,2,1],true),(1085086035472220160,4,[0,3,1],true),(281470681808895,4,[0,2,3],false),(18374966859414961920,4,[2,4,1,0],true),(57421771435671756,4,[0,4,2],false),(11574427654092267680,3,[1,4,3],false),(12249977906276641280,3,[1,4,2],false),(17361641481138401520,4,[3,4,1,0],true),(868082074056920076,4,[0,4,3],false),(56294136361779,4,[0,2,3],false),(225176545447116,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_Z_ok : ∀ s ∈ s32_Z, d6 true s32_R s32_T s := rk0 (yq0 (w := 18) s32_B s6_B s6_L (by decide +kernel)) (rk0 (yq0 (w := 0) s32_B s29_B s29_L (by decide +kernel)) (rk0 (yq0 (w := 16) s32_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 16) s32_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 0) s32_B s17_B s17_L (by decide +kernel)) (rk0 (yq0 (w := 8) s32_B s12_B s12_L (by decide +kernel)) (rk0 (yq0 (w := 2) s32_B s20_B s20_L (by decide +kernel)) (rk0 (yq0 (w := 5) s32_B s9_B s9_L (by decide +kernel)) (rk0 (yq0 (w := 9) s32_B s9_B s9_L (by decide +kernel)) (rk0 (yq0 (w := 4) s32_B s12_B s12_L (by decide +kernel)) (rk0 (yq0 (w := 2) s32_B s20_B s20_L (by decide +kernel)) (rk0 (yq0 (w := 0) s32_B s17_B s17_L (by decide +kernel)) (rk0 (yq0 (w := 2) s32_B s17_B s17_L (by decide +kernel)) zNil))))))))))))
def s32_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(6,[(0,0,1)]),(0,[(1,1,2)])]
def s32_t : Tabs := (s32_C.map (pk0 true s32_Z),[],[[],[2]],[4,6,8,10,12,13,15,16,17,19,20,21,22,25,26,29,30],[0,2,3,5,7,9,11,18,23,27,31])
def s32_PM : LN := [16,64,256,1024,4096,8192,32768,65536,131072,524288,1048576,2097152,4194304,33554432,67108864,536870912,1073741824]
def s32_QM : LN := [1,4,8,32,128,512,2048,262144,8388608,134217728,2147483648]
def s32_C16 := p9 s32_t.cuts
def s32_K16 := p9 (s32_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : zx0 true s32_R s32_T s32_E s32_t 15 15 2047 17 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,127]) s32_PM s32_QM s32_C16 s32_K16 := jx0 s32_B (mk0 s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_P : LLN := [[0,3,1,2,10,6,8,5,11,4,9,7,16,17,18,12],[15,19,20,51,22,21,35,37,52,24,27,30,31,32,34,39],[40,45,56,57,26,28,33,36,38,41,48,14,49,50,54,55],[87,23,64,25,42,43,44,47,53,58,29,59,69,70,71,72],[65,73,80,66,46,83,97,98,84,85,138,144,68,77,78,88],[89,90,91,104,107,13,63,67,81,128,131,130,132,135,139,147],[154,160,60,61,175,176,178,180,163,181,164,145,185,74,75,76],[79,192,194,195,166,199,167,148,168,149,92,93,94,95,209,96],[210,99,100,101,215,103,102,216,169,150,105,106,170,143,108,109],[110,111,112,226,114,171,115,229,230,118,232,120,121,122,123,124],[238,126,240,173]]
def s32_d_3 : LLN := [[w38,w43,w3,w24],[w43,w44,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : r5 true s32_T 3 s32_d_3 := yx0 (nl := 0) (nx := []) (fx0 s32_P 0 []) s32_cfg (r6 true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := p9 s32_d_3
theorem s32_n_3 : 2 = s32_d_3.length := rfl
def s32_d_4 : LLN := [[w45,w4,w3,w5,w24],[w38,w46,w47,w3,w24],[w38,w27,w46,w3,w24],[w27,w48,w44,w3,w5],[w27,w46,w44,w3,w5],[w43,w4,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : r5 true s32_T 4 s32_d_4 := yx0 (nl := 2) (nx := s32_x_3) (fx0 s32_P 5 [117493668699]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := p9 s32_d_4
theorem s32_n_4 : 6 = s32_d_4.length := rfl
def s32_d_5 : LLN := [[w49,w4,w3,w5,w24],[w50,w4,w2,w3,w5,w24],[w9,w48,w2,w3,w5,w24],[w46,w9,w2,w3,w5,w24],[w51,w4,w2,w3,w24],[w38,w4,w47,w3,w52,w24],[w38,w27,w4,w3,w52,w24],[w27,w44,w4,w3,w53,w5],[w54,w4,w2,w3,w5,w24],[w4,w47,w3,w5,w55,w24],[w56,w4,w47,w3,w5,w24],[w27,w4,w3,w5,w55,w24],[w56,w27,w4,w3,w5,w24],[w27,w4,w3,w57,w53,w5],[w58,w4,w2,w3,w5,w24],[w4,w21,w2,w59,w5,w24],[w4,w47,w3,w59,w5,w24],[w27,w4,w3,w59,w5,w24],[w4,w2,w60,w59,w5,w24],[w61,w4,w47,w3,w5,w24],[w61,w27,w4,w3,w5,w24],[w38,w4,w2,w62,w24],[w38,w27,w44,w4,w3,w5],[w4,w63,w2,w3,w5,w24],[w38,w4,w47,w3,w12,w24],[w38,w27,w4,w3,w12,w24],[w38,w46,w2,w3,w24],[w38,w64,w4,w2,w3,w24],[w4,w2,w3,w65,w5,w24],[w66,w4,w2,w3,w5],[w27,w44,w4,w3,w5,w12],[w67,w4,w2,w3,w5,w24],[w48,w44,w2,w3,w5,w24],[w46,w44,w2,w3,w5,w24],[w48,w4,w47,w3,w5,w24],[w46,w4,w47,w3,w5,w24],[w42,w4,w68,w3,w5,w24],[w42,w68,w3,w5,w24],[w42,w4,w3,w69,w24],[w42,w3,w69,w24],[w27,w48,w4,w3,w5,w24],[w27,w46,w4,w3,w5,w24],[w70,w4,w2,w12,w24],[w71,w4,w2,w12,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : r5 true s32_T 5 s32_d_5 := yx0 (nl := 6) (nx := s32_x_4) (fx0 s32_P 134 [10448510711570104832,16384294813272055920,12805113020792549650,267859045642877714,10417419243012431979,2164271357745957120,651084958198139187,2180270604212626478,3129315727500359136,7053030933974618475,15894]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := p9 s32_d_5
theorem s32_n_5 : 44 = s32_d_5.length := rfl
def s32_d_6_0 : LLN := [[w4,w2,w3,w72,w5,w24],[w9,w4,w73,w3,w5,w24],[w9,w4,w2,w3,w53,w5,w24],[w38,w9,w4,w2,w3,w5,w24],[w9,w4,w3,w7,w5,w24],[w9,w4,w2,w3,w5,w12,w24],[w32,w10,w4,w3,w5,w24],[w4,w2,w3,w74,w5,w24],[w4,w2,w3,w5,w75],[w4,w76,w2,w3,w5],[w38,w4,w2,w3,w5,w24],[w4,w2,w3,w77,w5,w24],[w1,w4,w2,w53,w5,w24],[w1,w78,w4,w2,w3,w5,w24],[w38,w1,w4,w2,w3,w5,w24],[w1,w4,w2,w5,w12,w24],[w38,w4,w2,w3,w52,w24],[w44,w4,w2,w3,w53,w5,w24],[w4,w79,w2,w3,w53,w5,w24],[w4,w21,w2,w3,w5,w52,w24],[w4,w47,w2,w3,w53,w5,w24],[w4,w47,w3,w53,w5,w24],[w27,w4,w3,w53,w5,w24],[w4,w2,w3,w5,w55,w24],[w56,w4,w2,w3,w5,w24],[w4,w2,w3,w57,w53,w5,w24],[w4,w2,w60,w3,w5,w52,w24],[w38,w4,w80,w2,w3,w5,w24],[w38,w4,w2,w3,w59,w5,w24],[w4,w2,w3,w59,w5,w24],[w61,w4,w2,w3,w5,w24],[w38,w4,w2,w81,w3,w5,w24],[w4,w2,w3,w53,w5,w24],[w38,w4,w2,w3,w5,w82,w24],[w38,w6,w4,w2,w3,w5,w24],[w38,w20,w4,w2,w3,w24],[w38,w44,w4,w2,w3,w5,w24],[w38,w4,w21,w2,w3,w5,w24],[w38,w16,w4,w2,w3,w5,w24],[w38,w4,w47,w2,w3,w5,w24],[w38,w4,w47,w3,w5,w24],[w38,w27,w4,w3,w5,w24],[w38,w4,w2,w3,w12,w24],[w38,w28,w4,w2,w3,w24],[w38,w4,w2,w60,w3,w5,w24],[w38,w83,w4,w2,w3,w5,w24],[w4,w84,w3,w5,w24],[w85,w4,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_0 : r5 true s32_T 6 s32_d_6_0 := yx0 (nl := 44) (nx := s32_x_5) (fx0 s32_P 650 [3995574973653586084,4621258757534556168,6012870652086976592,5774178084592947714,2324424423696921088,12690621636559250011,7071863214494213156,3594187143364441908,9646743458817368094,819851167879135366,16322842648712717030,11610282257619001845,7165758565989431063,3679843523514954086,1612818296029451008,8145629851884413718,16578138570190053555,13234807389500423697,3179302890009303824,2382823190899466272,88065055212519456,17370698499046523920,13385631513923621200,7450749286436940863,38130693056765991,8606794580612026679,777574317523625984,1690292835887167329,2317678234308752247,9328954548388282816,8823157501045668352,1672930768861003895,8590072100211986785,3970539997257334803,14702901720656556902,9236886011340214755,8145921181576114999,5908760095069717539,3709580440959451699,6125823709534696192,3459673473774523184,6646384214788092645,7358344615561728819,4166361115861481079,1706040961649467699,16221404737783951804,2729214428521176657,842458025997294]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_1 : LLN := [[w4,w2,w3,w62,w5,w24],[w4,w2,w3,w86,w24],[w87,w4,w2,w5,w24],[w4,w2,w3,w5,w88],[w4,w89,w2,w3,w5],[w4,w2,w3,w90,w5,w24],[w44,w4,w2,w3,w5,w91],[w27,w44,w4,w3,w5],[w44,w4,w2,w3,w5,w12,w24],[w44,w4,w2,w3,w5,w92],[w4,w93,w3,w5,w24],[w94,w4,w3,w5,w24],[w4,w95,w3,w5,w24],[w4,w96,w3,w5,w24],[w41,w97,w4,w2,w3,w5],[w41,w27,w4,w3,w5],[w4,w2,w3,w98,w5,w24],[w4,w2,w99,w3,w5,w24],[w100,w4,w2,w3,w5,w24],[w4,w2,w3,w17,w5,w24],[w31,w4,w2,w3,w5,w24],[w101,w4,w2,w3,w5,w24],[w4,w102,w2,w3,w5,w24],[w103,w4,w2,w3,w5,w24],[w27,w4,w47,w3,w5],[w4,w47,w2,w3,w5,w12,w24],[w27,w4,w3,w5,w24],[w4,w47,w3,w5,w12,w24],[w4,w47,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_1 : r5 true s32_T 6 s32_d_6_1 := yx0 (nl := 44) (nx := s32_x_5) (fx0 s32_P 559 [2442370699861861899,2180586863917412384,16455614790450082273,3594187177246916113,16149400156738412830,12818685131122151439,6787457905851763552,11606059925025853601,576478349714723098,689103589526603453,10417117929732149289,1412214491625591561,7787791935348744091,18216375460331723313,432487470047768940,2166761591546268478,18303157797469946339,1288111964905411081,193093908997857310,16365537759848423710,15451289437650165249,16182242921032844811,78283105699238031,1612588841907066881,2382934236223468305,2377922005880078638,2463472308398498110,5631370953002984243,3688451397916701219,16155910575591784960,2388629647345931331,1830012017005330,9013045072254276,2306509327574372642,230884110844957761,135844670241374976,3549221487190819858,1441717038361923853,10384792633772871648,5492719282160538080,157855841481714461,2377986447084753922,1188424598135365918,385054]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_2 : LLN := [[w4,w68,w2,w3,w5,w24],[w68,w2,w3,w5,w24],[w42,w4,w2,w3,w5,w24],[w42,w2,w3,w5,w24],[w4,w2,w3,w69,w24],[w4,w104,w2,w5,w24],[w27,w4,w68,w3,w5,w24],[w27,w68,w3,w5,w24],[w27,w42,w4,w3,w5,w24],[w27,w42,w3,w5,w24],[w27,w4,w3,w69,w24],[w27,w4,w104,w5,w24],[w27,w4,w3,w5,w12,w24],[w4,w2,w3,w105,w5,w24],[w70,w4,w2,w3,w5,w24],[w4,w2,w11,w12,w24],[w48,w4,w2,w3,w5,w24],[w46,w4,w2,w3,w5,w24],[w4,w106,w2,w3,w5,w12,w24],[w4,w2,w3,w5,w107,w12,w24],[w4,w108,w2,w3,w5,w24],[w13,w4,w2,w3,w5,w24],[w4,w2,w3,w5,w12,w24],[w4,w2,w3,w109,w5,w24],[w110,w4,w2,w3,w5,w24],[w4,w2,w3,w5,w111,w24],[w4,w2,w3,w112,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_2 : r5 true s32_T 6 s32_d_6_2 := yx0 (nl := 44) (nx := s32_x_5) (fx0 s32_P 621 [440879853727122944,3842437177050932798,16437584486075466278,16149415750732357201,2545995332785922087,136548658427331072,136548659600098350,7926867842894267486,3954301340542574088,5899748591158577120,13308224723144335390,10417359331268791053,16181595455250240224,136548679243464737,10016158875866373641,996702940032925915,3315257584701948222,61728820614287844,16451090703503331136,15915754351416581713,2184777982959027165,1648350312035115152,6773942833658324254,15055837295463896132,3321061453041292739,3683403814646190867,1153236187750728209,1153236179162759697,16434070665406124356,16455614790451863057,1297080088527724049,11989345271328878899,1732232550468983,6994480643282702886,18022952402956584547,559245685534652128,2168219411122689060,8291516008498362134,11610282257713987895,1433176229620691223,1386563465547048758,144746394740084243,3679442233226956817,3459612443890753538,5866607780782531413,16226805019201110549,2166763653144051969,13476844043069302]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_3 : LLN := [[w113,w4,w2,w5,w24],[w114,w4,w2,w3,w5,w24],[w115,w4,w2,w3,w5,w24],[w4,w116,w3,w5,w24],[w117,w4,w3,w5,w24],[w4,w118,w2,w3,w5,w24],[w119,w4,w2,w3,w5,w24],[w4,w120,w3,w5,w24],[w4,w121,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_3 : r5 true s32_T 6 s32_d_6_3 := yx0 (nl := 44) (nx := s32_x_5) (fx0 s32_P 147 [1288906980531785185,16149400156771582078,2306406041275019537,7147512100466602465,2440984197613888224,3594189848650322094,1260447012093210654,16149400156771582003,1233425422919794725,3594186975870050355,2729214436310835230,1201935397017477406,385054]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6 : LLN := ((s32_d_6_0 ++ s32_d_6_1) ++ (s32_d_6_2 ++ s32_d_6_3))
theorem s32_l_6 : r5 true s32_T 6 s32_d_6 := (r7 (r7 s32_l_6_0 s32_l_6_1) (r7 s32_l_6_2 s32_l_6_3))
def s32_x_6 := p9 s32_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_6 : 113 = s32_d_6.length := by decide +kernel
def s32_d_7_0 : LLN := [[w9,w4,w2,w3,w5,w24],[w4,w2,w73,w3,w5,w24],[w32,w4,w2,w3,w5,w24],[w10,w4,w2,w3,w5,w24],[w1,w4,w2,w3,w5,w24],[w4,w2,w3,w53,w5,w24],[w38,w4,w2,w3,w5,w24],[w25,w4,w2,w3,w5,w24],[w44,w4,w2,w3,w5,w24],[w4,w2,w3,w5,w24,w91],[w41,w4,w2,w3,w5,w24],[w97,w4,w2,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_0 : r5 true s32_T 7 s32_d_7_0 := yx0 (nl := 113) (nx := s32_x_6) (fx0 s32_P 693 [17447527845155708962,12862880878282547937,12695459272716463649,3399697315330394195,396321528100707873,16509706822419067520,2306408166814010881,5764660300666114048,4890946741393573856,2729234152086835200,2162261214244839426,2306411594198032386,11186413856413049856,16299127534893797922,3076770996571761921,16312566188864703332,1252006743795590282,3404178228537073423,2180041355816014099,16216333109852774321,4912176021268143685,13971905540748606230,4782896179828580626,14646019124415972080,3899583009411559674,6922059411595488710,361738445977113336,1805781254806794909,13329532310801019335,3586892123535664467,6007192616221324077,8702986125025557813,1233484023804788435,17442724493667672525,3400747123362554258,14047027410901147163,6778451927189295588,2162431508596265444,17884657821333066024,17492403173362731234,4767725893136882,578994577663334528,1081199471819291008,1432288722879217924,15999105850501358366,1314769624805805826,16155221185004757022,16155520171644215346,281479271956257,16149400158080270339,3315178405567144434,1333593418491964929,7367716577915256705,7138405614989771576,3494811048786036790,5372321188085856,196657]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_1 : LLN := [[w4,w21,w2,w3,w5,w24],[w4,w2,w3,w7,w5,w24],[w19,w4,w2,w3,w5,w24],[w0,w4,w2,w3,w5,w24],[w4,w47,w2,w3,w5,w24],[w4,w47,w3,w5,w24],[w4,w2,w3,w5,w24,w122],[w22,w4,w2,w3,w5,w24],[w27,w4,w2,w3,w5,w24],[w27,w4,w3,w5,w24],[w4,w2,w11,w3,w5,w24],[w4,w2,w3,w5,w12,w24],[w15,w4,w2,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_1 : r5 true s32_T 7 s32_d_7_1 := yx0 (nl := 113) (nx := s32_x_6) (fx0 s32_P 701 [2167324833311945250,2450769705613243333,1306609187784131570,4818076624101666,11596791310421355297,2387503745959260896,2449993390285270530,13692350255746782226,1306699073396560418,2674616057202876450,16312046875459534692,252206201915499063,738308924293251870,6774258285970334208,153650283134656514,16212993851529499168,144926636282895873,3736931273516232994,2315448489363775968,2450558539798814754,1571789393310654978,18212873562602279967,184657707393823187,7057512207264907778,16221968263021592881,180953787765104177,2246735601137222146,3665950850278235669,2471106361574961888,3612469788646994418,2175767614501040674,17580329040151978464,4963007408195371087,5715596452674011983,2441093807122619908,1305489752391238680,2450048358081905152,17789272683391747536,5710710525223391168,14191699286057873673,5706576384629011920,17407291070130763726,1289208183046353281,1288942158394380049,1288906972729446958,10516782609178104718,1583684602701527521,14354650111038086961,4711067641525464189,299212458801054484,17514923311084205087,3594208064458396049,1262979326561694177,72375928173458929,1225261748663279905,16228566339355021796,138622721541173]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_2 : LLN := [[w4,w2,w60,w3,w5,w24],[w4,w2,w3,w5,w24,w92],[w123,w4,w2,w3,w5,w24],[w124,w4,w2,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_2 : r5 true s32_T 7 s32_d_7_2 := yx0 (nl := 113) (nx := s32_x_6) (fx0 s32_P 229 [16268674992681598980,9306271518813235,4508010575626273,16277695013168611344,1229482768302300977,4679273212417016064,3377724952924320480,1240442630714697456,16155502664276250899,2330313741191864370,1155014020733267968,16365541049021509632,1360105861053349377,2162347087561765600,3688448170032042275,36841441059758088,3458817303314432307,13511018193957169]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7 : LLN := (s32_d_7_0 ++ (s32_d_7_1 ++ s32_d_7_2))
theorem s32_l_7 : r5 true s32_T 7 s32_d_7 := (r7 s32_l_7_0 (r7 s32_l_7_1 s32_l_7_2))
def s32_x_7 := p9 s32_d_7
theorem s32_n_7 : 29 = s32_d_7.length := rfl
def s32_d_8 : LLN := [[w4,w2,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : r5 true s32_T 8 s32_d_8 := yx0 (nl := 29) (nx := s32_x_7) (fx0 s32_P 42 [11181729150315207515,11280931497360170492,1152231544097451259,14752890452437025216,17586448708387599565,743850512144]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := r9 s32_B s32_l_8 (by decide +kernel)

def stop_T : Nat := 3674744516310457582
def stop_R : LN := [0,1,2,3,4,5]
def stop_E : L3 := [(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,0,16),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : f6 stop_T stop_R stop_E = true := by decide +kernel
def stop_Z : List d5 := [(4919131752989213764,5,[2,4,3,5],true),(17361641481138401520,8,[5,3,1,0,4],false),(1085086035472220160,4,[0,1,5,3],true),(18374966859414961920,7,[5,0,1,4,2],false),(5787213827046133840,6,[5,1,3,4],false),(6148914691236517205,7,[5,3,1,2,4],false),(1085102592571150095,7,[3,5,1,0,4],false),(225176545447116,5,[2,0,3,5],true),(17294086455919964160,5,[4,1,5,0],true),(18446744069414584320,8,[3,1,2,0,4],false),(858993459,6,[3,2,0,4],false),(3689348813882916864,6,[3,2,0,4],false),(723401728380766730,4,[4,1,5,3],true),(6124988953138320640,4,[5,4,1,2],false),(18374686483949813760,4,[5,1,0,2],false),(6148820867675914240,4,[2,1,5,3],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, d6 true stop_R stop_T s := rk0 (yq0 (w := 2) stop_B s1_B s1_L (by decide +kernel)) (rk0 (yq0 (w := 4) stop_B s11_B s11_L (by decide +kernel)) (rk0 (yq0 (w := 16) stop_B s12_B s12_L (by decide +kernel)) (rk0 (yq0 (w := 8) stop_B s15_B s15_L (by decide +kernel)) (rk0 (yq0 (w := 4) stop_B s5_B s5_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s16_B s16_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s19_B s19_L (by decide +kernel)) (rk0 (yq0 (w := 2) stop_B s1_B s1_L (by decide +kernel)) (rk0 (yq0 (w := 12) stop_B s10_B s10_L (by decide +kernel)) (rk0 (yq0 (w := 32) stop_B s23_B s23_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s21_B s21_L (by decide +kernel)) (rk0 (yq0 (w := 32) stop_B s21_B s21_L (by decide +kernel)) (rk0 (yq0 (w := 1) stop_B s12_B s12_L (by decide +kernel)) (rk0 (yq0 (w := 8) stop_B s14_B s14_L (by decide +kernel)) (rk0 (yq0 (w := 24) stop_B s24_B s24_L (by decide +kernel)) (rk0 (yq0 (w := 16) stop_B s12_B s12_L (by decide +kernel)) zNil)))))))))))))))
set_option maxRecDepth 16384 in
def stop_C : List (Nat × L3) := [(0,[(0,0,2)]),(0,[]),(1,[]),(2,[]),(3,[(3,1,3),(3,1,4)]),(1,[(0,0,2)]),(3,[(0,0,2),(1,1,4)]),(4,[(0,0,1)]),(1,[(3,0,2)]),(3,[(3,0,2),(1,1,4)]),(5,[(3,0,2),(2,1,3)]),(6,[(0,1,2)]),(7,[(2,0,1)]),(3,[(3,1,4),(0,0,2)]),(4,[]),(8,[(1,0,3)]),(6,[]),(5,[(0,1,4),(0,1,3)]),(9,[(0,0,2),(1,5,3)]),(5,[]),(10,[]),(7,[]),(11,[]),(3,[(1,1,2)]),(10,[(0,0,1)]),(7,[(0,0,2)]),(8,[]),(3,[]),(10,[(2,1,2)]),(1,[(0,1,4)]),(3,[(3,1,4)]),(5,[(0,1,4)]),(9,[(2,2,3)]),(5,[(2,1,4)]),(9,[(2,0,4),(2,2,3)]),(3,[(1,1,4)]),(12,[]),(13,[]),(10,[(2,0,2),(1,4,3)]),(9,[(2,0,3),(1,5,4)]),(9,[(2,0,3),(2,5,4)]),(3,[(1,1,3)]),(9,[(2,0,3),(1,3,4)]),(10,[(2,0,2)]),(3,[(0,0,2)]),(10,[(1,2,3)]),(1,[(0,0,2),(1,3,4)]),(9,[(0,0,2),(1,3,4)]),(1,[(0,1,4),(1,3,4)]),(1,[(2,1,4),(1,3,4)]),(9,[(2,0,4),(1,3,4)]),(9,[(1,3,4),(0,5,0)]),(3,[(3,1,3)]),(1,[(1,2,4)]),(3,[(1,2,3)]),(10,[(2,0,3)]),(9,[(3,1,4),(3,5,0)]),(3,[(3,2,3)]),(1,[(3,2,4),(3,5,1)]),(9,[(3,1,4),(0,0,2)]),(1,[(3,2,4)]),(1,[(2,1,4),(0,0,2)]),(10,[(0,0,1),(1,4,2)]),(1,[(0,1,4),(1,5,3)]),(9,[(2,0,4),(1,5,3)]),(9,[(2,0,3)]),(1,[(1,3,4)]),(9,[(1,3,4)]),(14,[]),(9,[(3,3,4)]),(9,[(2,0,1)]),(9,[(3,1,4)]),(9,[(0,0,2)]),(9,[(0,0,4)]),(15,[]),(1,[(2,1,4)]),(9,[(2,0,4)]),(9,[])]
def stop_t : Tabs := (stop_C.map (pk0 true stop_Z),[],[[]],[1,2,6,10,11,12,15,16,25,26,28,29,30,33,35,39,46,48,50,51,54,57,60],[0,4,8,9,13,24,34,38,41,42,43,47,56,58,59,62])
def stop_PM : LN := [2,4,64,1024,2048,4096,32768,65536,33554432,67108864,268435456,536870912,1073741824,8589934592,34359738368,549755813888,70368744177664,281474976710656,1125899906842624,2251799813685248,18014398509481984,144115188075855872,1152921504606846976]
def stop_QM : LN := [1,16,256,512,8192,16777216,17179869184,274877906944,2199023255552,4398046511104,8796093022208,140737488355328,72057594037927936,288230376151711744,576460752303423488,4611686018427387904]
def stop_C16 := p9 stop_t.cuts
def stop_K16 := p9 (stop_t.kws.map kv0)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : zx0 true stop_R stop_T stop_E stop_t 78 78 65535 23 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,281479271743489,4503668347895824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,255]) stop_PM stop_QM stop_C16 stop_K16 := jx0 stop_B (mk0 stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_P : LLN := [[20,1,19,14,27,3,12,16,21,24,2,28,22,11,33,5],[25,18,31,30,41,13,7,29,0,36,43,44,45,37,78,52],[55,79,34,6,80,85,26,32,81,83,84,57,82,35,86,15],[87,88,89,53,60,90,91,62,23,47,54,65,38,58,61,94],[95,69,96,99,100,101,73,4,8,9,10,17,39,40,42,46],[48,49,50,51,56,59,63,64,66,67,68,92,93,70,97,98],[71,102,72,103,74,104,75,76,77]]
def stop_d_4 : LLN := [[w125,w2,w105,w126,w24],[w127,w2,w105,w126,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : r5 true stop_T 4 stop_d_4 := yx0 (nl := 0) (nx := []) (fx0 stop_P 0 []) stop_cfg (r6 true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := p9 stop_d_4
theorem stop_n_4 : 2 = stop_d_4.length := rfl
def stop_d_5 : LLN := [[w25,w128,w125,w2,w5,w24],[w127,w25,w128,w2,w5,w24],[w125,w2,w105,w5,w24,w91],[w4,w125,w2,w11,w126,w24],[w129,w125,w2,w53,w5,w91],[w127,w2,w105,w5,w24,w91],[w2,w105,w126,w24,w130],[w127,w4,w2,w11,w126,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : r5 true stop_T 5 stop_d_5 := yx0 (nl := 2) (nx := stop_x_4) (fx0 stop_P 7 [30518304264895548]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := p9 stop_d_5
theorem stop_n_5 : 8 = stop_d_5.length := rfl
def stop_d_6 : LLN := [[w129,w25,w4,w125,w2,w5,w24],[w25,w128,w2,w5,w24,w130],[w131,w20,w4,w125,w2,w5,w24],[w127,w131,w20,w4,w2,w5,w24],[w4,w125,w2,w3,w5,w24,w132],[w133,w4,w125,w2,w3,w5,w24],[w20,w125,w2,w3,w5,w24,w91],[w4,w125,w2,w11,w5,w24,w91],[w129,w4,w125,w2,w3,w5,w91],[w4,w125,w2,w3,w126,w5,w24],[w2,w105,w5,w24,w91,w130],[w4,w2,w11,w126,w24,w130],[w4,w125,w2,w105,w5,w24],[w4,w128,w125,w2,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : r5 true stop_T 6 stop_d_6 := yx0 (nl := 8) (nx := stop_x_5) (fx0 stop_P 64 [14174732158393557308,5416687950820867000,15860862865105401531,5582023529417264565,18181066001041085653,10140746452501847125,16971285899492252]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := p9 stop_d_6
theorem stop_n_6 : 14 = stop_d_6.length := rfl
def stop_d_7_0 : LLN := [[w4,w2,w134,w3,w5,w24,w130],[w4,w2,w73,w11,w5,w24,w130],[w25,w4,w125,w2,w5,w24],[w25,w4,w2,w29,w5,w24,w130],[w129,w25,w4,w2,w5,w24,w130],[w131,w20,w4,w2,w5,w24,w130],[w4,w2,w3,w5,w24,w132,w130],[w133,w4,w2,w3,w5,w24,w130],[w20,w2,w3,w5,w24,w91,w130],[w20,w4,w125,w2,w3,w5,w24],[w4,w125,w2,w3,w5,w24,w91],[w4,w2,w11,w5,w24,w91,w130],[w4,w2,w3,w29,w5,w91,w130],[w129,w4,w2,w3,w5,w91,w130],[w4,w2,w3,w126,w5,w24,w130],[w135,w4,w2,w3,w5,w24,w130],[w97,w4,w2,w11,w5,w24,w130],[w129,w97,w4,w2,w3,w5,w130],[w4,w2,w11,w5,w24,w122,w130],[w4,w2,w3,w136,w5,w24,w130],[w4,w137,w2,w3,w5,w24,w130],[w27,w4,w2,w11,w5,w24,w130],[w4,w125,w2,w11,w5,w24],[w129,w4,w125,w2,w3,w5,w24],[w4,w2,w105,w5,w24,w130],[w4,w2,w3,w5,w138,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : r5 true stop_T 7 stop_d_7_0 := yx0 (nl := 14) (nx := stop_x_6) (fx0 stop_P 892 [2166796576215859714,122072614197885607,3700608227737853405,15959567096860087097,10786659161012394820,16336210275429726571,819116237029292978,4020530721821426174,821825738633874231,14753986892804788401,5941153405328732348,13117597079165037627,10032701366717165800,3679031223390549387,15846822056142126026,3236729504725675227,15896649724182342891,1175737754985387308,12058200176135707920,1221975388120196519,12033917526243744517,6030349703916795258,2442053883817762796,18163378230783634274,11188326427851862815,76578509633008164,3119670434676288412,13914628687145326097,13483233900935379743,2045022435674231839,1157443916220367297,15265033586289130412,7877699207975324341,6474862576256267059,6464201977996428725,7735270207593633179,7096401229782693477,11212705305586269026,8885903696668575829,6152468200715068482,6464198132228660027,8897813769887397188,11194394480123645968,1953159408634148221,8838033962593625424,2178336707439772262,6598712869826102200,3802240639227951451,16551631549638601619,7354697611515114289,15802089340529230933,6150047499027700565,4994445212292323673,2383929866959804757,15743021758137045281,5772237051403509727,1705298627311771941,1734185040117515265,946020701534379025,13579851905390502415,13356437967213016923,16814568931390594710,11221206212603126257,1021100141456374203,6610066797468822459,10433356755087047065,16792985861688797982,12739188842749289649,1225080648883813658,18066953390204957360,6971791884041403440,3255600565382982571,15977889381098941747,13672046371850995906,16990448869246941910,14319409251461752497,17642770596846159544,9295713195824937905,2604531641375898040,28422210]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : LLN := [[w4,w128,w2,w3,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : r5 true stop_T 7 stop_d_7_1 := yx0 (nl := 14) (nx := stop_x_6) (fx0 stop_P 35 [6146352927900677461,4910650082550284560,5497982532384922370]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : LLN := (stop_d_7_0 ++ stop_d_7_1)
theorem stop_l_7 : r5 true stop_T 7 stop_d_7 := (r7 stop_l_7_0 stop_l_7_1)
def stop_x_7 := p9 stop_d_7
theorem stop_n_7 : 27 = stop_d_7.length := rfl
def stop_d_8_0 : LLN := [[w4,w2,w73,w3,w5,w24,w130],[w25,w4,w2,w5,w24,w130],[w20,w4,w2,w3,w5,w24,w130],[w4,w2,w3,w5,w24,w91,w130],[w97,w4,w2,w3,w5,w24,w130],[w26,w4,w2,w3,w5,w24,w130],[w4,w2,w3,w5,w24,w122,w130],[w27,w4,w2,w3,w5,w24,w130],[w4,w125,w2,w3,w5,w24],[w4,w2,w11,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : r5 true stop_T 8 stop_d_8_0 := yx0 (nl := 27) (nx := stop_x_7) (fx0 stop_P 599 [2332346316633539554,4195726715971362850,9300356616606006295,3945997814499434513,12871954067129229406,8577983395306452848,12757308754882322955,15855991260899445520,795954656727211403,12817543272759807180,2826751186562892559,9424572493228206882,16289433809805558011,2180273619372008010,71971136264450555,17298321076071382593,16344111970991143680,2175769143645447126,1160821843948585244,2170484429749817425,2178114092964657107,4972817449525533400,2458100747087755973,5890375937996195202,4194874774864144416,2459299117189850938,16325234223711631366,9804724611283689012,17908680343006943361,7522355046623802960,11646714373387194904,2270594876833905,4891190676173205531,9079588920852865310,16437582872810095151,16145722496784645633,8139480075559231514,1879995925537543565,4698082778839648791,7601680600285457,1880841152138240289,1963011087826948375,9079764882768658864,15695274327779640623,1144029230590756969,15063443186226252560,10445167636491889941,3946011583880650315,4022592184466470777,17950857627611902991,10894094871572838768,678754460375087786]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : LLN := [[w4,w2,w3,w29,w5,w24,w130],[w129,w4,w2,w3,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : r5 true stop_T 8 stop_d_8_1 := yx0 (nl := 27) (nx := stop_x_7) (fx0 stop_P 175 [3423419350717589115,7474524446532183992,14658296562358220728,9360202141674856550,5361477824079628392,16466319996624877118,5196661945882345569,14241218952587281982,6291629925103641530,1980463563755969114,1105004479620956597,15364907821803746035,9609621109658941531,14559957848090887516,6323868882453067719,96505883296860]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : LLN := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : r5 true stop_T 8 stop_d_8 := (r7 stop_l_8_0 stop_l_8_1)
def stop_x_8 := p9 stop_d_8
theorem stop_n_8 : 12 = stop_d_8.length := rfl
def stop_d_9 : LLN := [[w4,w2,w3,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : r5 true stop_T 9 stop_d_9 := yx0 (nl := 12) (nx := stop_x_8) (fx0 stop_P 60 [13997870037715657666,11574253357897014313,17181797558173760,7857268828271152431,7629511642335188]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := r9 stop_B stop_l_9 (by decide +kernel)

def lr_T : Nat := 14771999557399094033
def lr_Z : List d5 := [(264913582878960,5,[5,0,3,1],false),(18374686483949813760,4,[5,1,0,2],false),(4919131752989213764,5,[2,4,3,5],true),(17361641481138401520,8,[5,3,1,0,4],false),(12249977906276641280,3,[5,1,4],false),(858993459,6,[3,2,0,4],false),(17294086455919964160,5,[4,1,5,0],true),(13889313184910721216,5,[0,4,3,5],true),(6148820867675914240,4,[2,1,5,3],true),(723401728380766730,4,[4,1,5,3],true),(1085086035472220160,4,[0,1,5,3],true),(65535,5,[3,2,0,1],false),(217020518514230019,4,[3,0,4],false),(14757395255531667456,5,[3,2,0,4],false),(225176545447116,5,[2,0,3,5],true),(18446744069414584320,8,[3,1,2,0,4],false),(1085102592571150095,7,[3,5,1,0,4],false),(6148914691236517205,7,[5,3,1,2,4],false),(17361641477096079360,6,[1,3,0,4],false),(4042322160,5,[0,3,1,4],false),(56294136361779,4,[3,2,0],false),(18374966855136706560,5,[1,0,4,2],false),(18374966859414961920,7,[5,0,1,4,2],false),(252645135,5,[3,0,4,1],false),(11574427654092267680,4,[4,1,5,3],true),(1431655765,4,[3,2,4,1],false),(12297735558912431445,7,[5,3,1,2,0],false),(5787213827046133840,6,[5,1,3,4],false),(14106333703424951235,9,[3,5,0,4,1],false),(4278255360,4,[0,4,2,1],false),(1085102592318504960,5,[3,1,0,4],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_Z_ok : ∀ s ∈ lr_Z, d6 true stop_R stop_T s := rk0 (yq0 (w := 4) stop_B s25_B s25_L (by decide +kernel)) (rk0 (yq0 (w := 24) stop_B s24_B s24_L (by decide +kernel)) (rk0 (yq0 (w := 2) stop_B s1_B s1_L (by decide +kernel)) (rk0 (yq0 (w := 4) stop_B s11_B s11_L (by decide +kernel)) (rk0 (yq0 (w := 9) stop_B s9_B s9_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s21_B s21_L (by decide +kernel)) (rk0 (yq0 (w := 12) stop_B s10_B s10_L (by decide +kernel)) (rk0 (yq0 (w := 6) stop_B s3_B s3_L (by decide +kernel)) (rk0 (yq0 (w := 16) stop_B s12_B s12_L (by decide +kernel)) (rk0 (yq0 (w := 1) stop_B s12_B s12_L (by decide +kernel)) (rk0 (yq0 (w := 16) stop_B s12_B s12_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s26_B s26_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s17_B s17_L (by decide +kernel)) (rk0 (yq0 (w := 34) stop_B s27_B s27_L (by decide +kernel)) (rk0 (yq0 (w := 2) stop_B s1_B s1_L (by decide +kernel)) (rk0 (yq0 (w := 32) stop_B s23_B s23_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s19_B s19_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s16_B s16_L (by decide +kernel)) (rk0 (yq0 (w := 36) stop_B s8_B s8_L (by decide +kernel)) (rk0 (yq0 (w := 4) stop_B s28_B s28_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s20_B s20_L (by decide +kernel)) (rk0 (yq0 (w := 40) stop_B s13_B s13_L (by decide +kernel)) (rk0 (yq0 (w := 8) stop_B s15_B s15_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s29_B s29_L (by decide +kernel)) (rk0 (yq0 (w := 5) stop_B s12_B s12_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s30_B s30_L (by decide +kernel)) (rk0 (jz0 (src := 0) (dst := 4) stop_B s31_B s31_L (by decide +kernel)) (rk0 (yq0 (w := 4) stop_B s5_B s5_L (by decide +kernel)) (rk0 (jz0 (src := 1) (dst := 2) stop_B s32_B s32_L (by decide +kernel)) (rk0 (yq0 (w := 8) stop_B s30_B s30_L (by decide +kernel)) (rk0 (yq0 (w := 32) stop_B s18_B s18_L (by decide +kernel)) zNil))))))))))))))))))))))))))))))
set_option maxRecDepth 16384 in
def lr_C : List (Nat × L3) := [(0,[]),(1,[(1,2,3)]),(2,[(0,0,2)]),(3,[(1,3,4),(1,2,4)]),(4,[]),(5,[(0,0,1),(1,4,2)]),(6,[(1,0,3)]),(5,[(0,0,1)]),(2,[]),(5,[(1,1,2),(1,2,3)]),(7,[(1,0,1)]),(8,[]),(5,[(1,2,3)]),(9,[]),(1,[]),(10,[]),(11,[]),(12,[]),(5,[]),(13,[]),(13,[(1,1,2)]),(5,[(1,1,2)]),(14,[(1,0,1)]),(14,[]),(13,[(0,0,1)]),(15,[(3,1,4),(0,0,2)]),(3,[(1,2,4)]),(16,[(1,2,4)]),(14,[(0,0,2)]),(7,[]),(15,[(3,1,4)]),(11,[(1,1,2)]),(11,[(1,1,2),(0,4,0)]),(5,[(1,0,3),(0,4,1)]),(15,[(1,2,3),(1,3,4)]),(3,[(1,3,4)]),(3,[]),(17,[(0,1,3),(0,1,4)]),(17,[]),(0,[(0,0,3)]),(18,[(0,1,3),(1,2,3)]),(5,[(1,1,2),(0,4,0)]),(6,[(0,1,2)]),(3,[(0,0,2),(1,3,4)]),(3,[(1,2,4),(0,5,1)]),(19,[(1,0,3)]),(16,[(0,1,2)]),(18,[(1,2,3)]),(3,[(1,3,4),(0,5,1)]),(16,[(0,0,2),(1,5,4)]),(5,[(1,0,2),(0,4,1)]),(17,[(0,1,3)]),(16,[]),(17,[(0,1,4)]),(20,[(0,0,1)]),(20,[]),(15,[]),(5,[(0,0,3)]),(5,[(1,0,3)]),(6,[]),(21,[(1,1,3)]),(15,[(1,2,3)]),(14,[(1,0,1),(0,4,2)]),(22,[(1,1,2)]),(23,[]),(5,[(0,0,2)]),(22,[(1,1,2),(0,5,3)]),(3,[(0,0,2)]),(22,[(1,1,2),(0,5,0)]),(24,[]),(16,[(0,0,2)]),(16,[(0,0,2),(1,5,3)]),(16,[(0,2,4)]),(22,[(0,2,3),(1,5,1)]),(13,[(1,2,3)]),(18,[(1,1,2)]),(15,[(0,0,2),(1,5,3)]),(3,[(0,1,2),(1,3,4)]),(3,[(0,1,2),(1,5,4)]),(3,[(1,2,4),(0,5,0)]),(15,[(1,2,3),(0,5,0)]),(25,[]),(18,[(0,1,3)]),(26,[]),(27,[(0,0,1)]),(27,[(0,2,3)]),(19,[]),(5,[(1,0,2)]),(22,[(0,2,3)]),(22,[(0,0,2)]),(5,[(0,1,3),(1,4,2)]),(11,[(0,0,1)]),(16,[(0,0,3)]),(3,[(0,1,2),(1,5,3)]),(16,[(0,2,3)]),(27,[]),(22,[(0,1,2)]),(3,[(1,2,3)]),(21,[]),(5,[(0,1,2)]),(28,[(0,0,4)]),(3,[(0,1,2)]),(16,[(0,0,4)]),(22,[]),(15,[(0,0,3)]),(22,[(0,0,3)]),(5,[(0,1,3)]),(5,[(0,2,3)]),(16,[(0,3,4)]),(15,[(0,0,2),(0,3,4)]),(22,[(0,1,3)]),(28,[(1,2,3)]),(16,[(1,0,2)]),(3,[(1,3,4),(0,5,2)]),(15,[(1,3,4)]),(15,[(0,0,2),(1,3,4)]),(15,[(0,0,4),(1,3,4)]),(15,[(1,3,4),(0,5,0)]),(29,[]),(30,[]),(28,[(0,1,4)]),(15,[(0,0,2)]),(18,[(1,1,3)]),(28,[]),(15,[(0,3,4)]),(18,[]),(15,[(0,0,4)])]
def lr_cuts : List CutV := lr_C.map (pk0 true lr_Z)
def lr_cuts16 := p9 lr_cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_cuts_ok : ∀ c ∈ lr_cuts, CutP true stop_R stop_T c := mk0 lr_Z_ok (by decide +kernel)
def lr_ch4s : List Ch4D := [(0,2,34,46),(34,48,56,57),(0,16,24,25),(0,1,9,25),(0,16,24,10),(24,10,42,46),(0,12,13,15),(8,10,42,46),(0,12,45,61),(0,1,9,57),(0,12,41,57),(24,26,58,51),(0,1,9,15),(34,50,56,57),(34,35,43,57),(24,26,8,12),(0,1,9,27),(0,48,56,57),(0,1,8,12),(24,28,13,15),(0,1,9,5),(34,50,42,46),(34,35,43,51),(0,10,42,46),(0,2,34,50),(0,2,34,35),(4,1,9,11),(0,1,24,26),(0,16,24,28),(0,16,24,26)]
def lr_ch4ms := p9 (lr_ch4s.map jg0)
def lr_perms : LLN := [[]]
def lr_MTs_m : LN := [9,24]
def lr_XTs_m : LN := [11,25,26]
def lr_PM_m : LN := [512,16777216]
def lr_QM_m : LN := [2048,33554432,67108864]
def lr_bp_m : bb0 := (7,8,9,63,lr_PM_m,lr_QM_m)
def lr_MTs_f : LN := [0,4,8,9,13,24,32,34,36,38,41,42,43,45,47,56,58,59,62,63]
def lr_XTs_f : LN := [1,2,3,5,6,10,11,12,15,16,17,20,25,26,28,29,30,31,35,37,39,44,46,48,50,52,54,55,57,60,61]
def lr_PM_f : LN := [1,16,256,512,8192,16777216,4294967296,17179869184,68719476736,274877906944,2199023255552,4398046511104,8796093022208,35184372088832,140737488355328,72057594037927936,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def lr_QM_f : LN := [2,4,8,32,64,1024,2048,4096,32768,65536,131072,1048576,33554432,67108864,268435456,536870912,1073741824,2147483648,34359738368,137438953472,549755813888,17592186044416,70368744177664,281474976710656,1125899906842624,4503599627370496,18014398509481984,36028797018963968,144115188075855872,1152921504606846976,2305843009213693952]
def lr_bp_f : bb0 := (2147483647,2147483648,(ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456]),(ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1048575]),lr_PM_f,lr_QM_f)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_cfg : CfgR lr_T stop_T stop_R lr_MTs_m lr_XTs_m lr_bp_m lr_MTs_f lr_XTs_f lr_bp_f lr_ch4s lr_cuts lr_perms 30 157 lr_ch4ms lr_cuts16 := vc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lr_cuts_ok (by decide +kernel) rfl rfl
def lr_P : LLN := [[3,0,38,25,30,32,68,89,36,51,43,44,39,41,66,34],[31,35,61,48,37,65,40,53,24,26,72,82,86,94,81,50],[133,7,1,77,46,111,52,64,119,91,73,28,76,83,45,58],[5,90,128,9,97,42,49,93,106,71,114,47,12,62,125,157],[54,56,59,67,95,117,159,29,33,158,121,105,107,164,166,118],[127,69,100,78,84,149,161,160,171,74,151,162,167,170,175,169],[186,135,57,168,172,176,165,185,131,163,178,180,184,190,174,179],[183,187,189,194,201,215,103,122,173,181,188,191,192,195,196,197],[202,203,205,211,212,85,108,112,144,2,182,199,200,204,207,208],[209,210,216,217,229,132,8,177,193,214,87,225,228,233,234,246],[262,269,270,271,274,116,120,309,198,206,213,79,104,218,223,224],[227,230,232,237,239,241,247,249,250,113,260,261,263,265,268,273],[275,277,279,280,287,288,289,296,299,310,312,80,102,221,222,231],[235,236,240,110,242,244,245,248,252,255,256,258,259,272,276,278],[282,283,284,291,294,295,298,300,301,302,303,304,305,306,311,313],[315,316,317,321,322,323,325,326,354,98,220,226,238,109,243,251],[253,254,257,264,266,285,286,290,292,293,297]]
def lr_d_1_6 : LLN := [[w139,w2,w140,w5,w91,w130],[w141,w125,w2,w53,w5,w24,w91],[w139,w2,w105,w5,w91,w130],[w142,w2,w143,w5,w24,w130],[w144,w4,w2,w105,w5,w24,w130],[w4,w2,w145,w11,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6 : qh0 1 lr_T 6 lr_d_1_6 := jc0 (nl_not := 0) (nl_bin := 0) (next_not := []) (next_bin := []) (nx_not := []) (nx_bin := []) (fx0 lr_P 39 [6581949032323289364,17689150167193075279,13165148568761883600,11195275038445362052,93]) lr_cfg (fun _ => kh0 0 lr_T 6) (fun _ => kh0 1 lr_T 5) rfl rfl rfl rfl (by decide +kernel)
def lr_x_1_6 := p9 lr_d_1_6
theorem lr_n_1_6 : 6 = lr_d_1_6.length := rfl
def lr_d_1_7 : LLN := [[w146,w4,w2,w11,w5,w24,w130],[w139,w2,w53,w5,w24,w91,w130],[w139,w2,w53,w5,w91,w130],[w146,w2,w53,w5,w24,w91,w130],[w139,w4,w2,w140,w5,w24,w130],[w139,w4,w2,w147,w5,w24,w130],[w148,w4,w2,w3,w5,w24,w130],[w139,w4,w2,w11,w5,w91,w130],[w141,w4,w125,w2,w3,w5,w24,w91],[w139,w4,w125,w2,w11,w5,w24],[w139,w4,w2,w3,w105,w5,w24,w130],[w139,w4,w2,w11,w105,w5,w24,w130],[w139,w4,w2,w105,w5,w24,w130],[w139,w4,w2,w11,w5,w24,w149],[w139,w4,w2,w150,w5,w24,w130],[w151,w4,w2,w11,w5,w24,w130],[w4,w2,w145,w3,w5,w24],[w139,w4,w152,w11,w5,w24,w130],[w139,w4,w2,w11,w5,w24,w153],[w139,w4,w2,w154,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7 : qh0 1 lr_T 7 lr_d_1_7 := jc0 (nl_not := 0) (nl_bin := 6) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (fx0 lr_P 386 [7812708926573581573,6324661342952350965,10199845019276345620,6565761939642238076,16290119240958363060,18234826572356371010,13093570301203117120,17468354720496203185,16113894800036351972,13527506132056656384,360377035262073691,17705251084077731153,1513593502793825344,6164738844055900401,16213006338399952252,13451455263431520946,6561530382520505616,1031049233647295868,1247549440891932175,15687547498016018703,1464752691976542645,1157794625383043343,12751297313169018960,17371792638029356412,15547930976876560656,76826261889832901,8947292971660415019,17371511162961624157,16092924481567260944,4477068574465064192,13671522135533494923,13599466729852229964,75997147954920635,14256080123737362677,1005807746741656903,15387974253544443251,1513593581335987544,6164738844055900401,400866172284]) lr_cfg (fun _ => kh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_x_1_7 := p9 lr_d_1_7
theorem lr_n_1_7 : 20 = lr_d_1_7.length := rfl
def lr_d_1_8_0 : LLN := [[w146,w4,w2,w3,w5,w24,w130],[w139,w4,w2,w53,w5,w24,w130],[w139,w4,w2,w3,w5,w52,w24,w130],[w139,w4,w2,w3,w5,w24,w91,w130],[w139,w4,w2,w3,w5,w91,w130],[w146,w4,w2,w3,w5,w24,w91,w130],[w139,w4,w125,w2,w3,w5,w24],[w139,w4,w2,w11,w3,w5,w24,w130],[w139,w4,w2,w11,w5,w24,w122,w130],[w139,w4,w2,w11,w5,w24,w130],[w139,w4,w2,w3,w5,w24,w23,w130],[w139,w4,w2,w3,w136,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8_0 : qh0 1 lr_T 8 lr_d_1_8_0 := jc0 (nl_not := 0) (nl_bin := 20) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (fx0 lr_P 539 [1324073623783350306,18113233690853254850,13493059628464595637,14180659555724868540,1298182470774105291,2173225217216750082,8945312328209986084,5413151869125811522,1496835876514449732,2306424788589941024,1007399900110443024,2865928169991946785,14495754605041233675,2310644650580514260,4767298602294972704,8944848320115912207,13002733316062519932,1318590130062144176,1120869787478659554,2865927806156714237,15929018374657359134,6750064254877683955,7788413563648868907,18113232510968128754,2526764771558761141,845456420156220028,10025577998099229451,149200369527958847,14256510327136854050,68270176491740708,4619773801478730527,17371809765180379425,4400187264822480736,2971637934835535245,10571075289521571227,13118789318360489804,1229220005210317049,15546959784783708240,11193086693583312837,15082893754485789231,1515946915338195187,9436542660672419087,5833606210041631791,13077430339751228827,5571227276400734713,94845907569187595,1297793168243224852,2500263984531308689,14638888781979941931,1005659457196088587,1297402374084681553,15136633605515776241,6712547609534146776,13026990954051203708,1490]) lr_cfg (fun _ => kh0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_d_1_8_1 : LLN := [[w139,w4,w2,w3,w5,w24,w149],[w151,w4,w2,w3,w5,w24,w130],[w139,w4,w152,w3,w5,w24,w130],[w139,w4,w2,w3,w5,w155,w24,w130],[w139,w4,w2,w3,w5,w24,w153]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8_1 : qh0 1 lr_T 8 lr_d_1_8_1 := jc0 (nl_not := 0) (nl_bin := 20) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (fx0 lr_P 221 [2387205912447287826,2867916160314245664,14677846075099301330,6743235731767663547,2382194339032994380,2943333396201422881,62808700399789090,3418498073898120237,14144888385759429705,1008525800441659940,5490133631012839937,4934894342524641838,14390377621108325469,2382130158309236036,10169130643191435487,6721560605578355341,3119357418127012476,10169427984177744276,3125261552099127842,14763517708010066143,12911605856420090407,14687007818378886091,80075716]) lr_cfg (fun _ => kh0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_d_1_8 : LLN := (lr_d_1_8_0 ++ lr_d_1_8_1)
theorem lr_l_1_8 : qh0 1 lr_T 8 lr_d_1_8 := (zh0 lr_l_1_8_0 lr_l_1_8_1)
def lr_x_1_8 := p9 lr_d_1_8
theorem lr_n_1_8 : 17 = lr_d_1_8.length := rfl
def lr_d_1_9 : LLN := [[w139,w4,w2,w3,w5,w24,w122,w130],[w139,w4,w2,w3,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_9 : qh0 1 lr_T 9 lr_d_1_9 := jc0 (nl_not := 0) (nl_bin := 17) (next_not := []) (next_bin := lr_d_1_8) (nx_not := []) (nx_bin := lr_x_1_8) (fx0 lr_P 126 [1301806451720847890,16324859401758319106,4405127116109627423,15143088952565283631,14461665536351390643,2468808989757266884,1108150635891655186,13623961412078596385,16210160548155284799,10069251757268185330,17920522608469067954,1138109928156820194,13535763498895734966,775640]) lr_cfg (fun _ => kh0 0 lr_T 9) (fun _ => lr_l_1_8) rfl lr_n_1_8 rfl rfl (by decide +kernel)
def lr_d_2_4 : LLN := [[w125,w2,w105,w126,w24],[w125,w2,w156,w126,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_4 : qh0 2 lr_T 4 lr_d_2_4 := jc0 (nl_not := 0) (nl_bin := 0) (next_not := []) (next_bin := []) (nx_not := []) (nx_bin := []) (fx0 lr_P 10 [19632296680192]) lr_cfg (fun _ => kh0 1 lr_T 4) (fun _ => kh0 2 lr_T 3) rfl rfl rfl rfl (by decide +kernel)
def lr_x_2_4 := p9 lr_d_2_4
theorem lr_n_2_4 : 2 = lr_d_2_4.length := rfl
def lr_d_2_5_0 : LLN := [[w125,w2,w105,w5,w24,w91],[w125,w2,w53,w126,w52,w24],[w2,w105,w126,w24,w130],[w4,w125,w2,w140,w29,w91],[w4,w125,w2,w140,w126,w24],[w2,w109,w53,w5,w157,w130],[w2,w158,w53,w5,w91,w130],[w18,w2,w140,w29,w91,w130],[w2,w159,w140,w5,w91,w130],[w2,w140,w136,w91,w130],[w93,w2,w140,w29,w91,w130],[w125,w2,w160,w5,w24,w91],[w125,w2,w140,w5,w91,w161],[w125,w2,w162,w140,w5,w91],[w125,w2,w140,w29,w5,w91],[w125,w2,w140,w29,w91],[w125,w2,w140,w126,w24,w91],[w125,w2,w163,w5,w24,w91],[w125,w2,w53,w126,w24,w164],[w125,w2,w156,w5,w24,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_0 : qh0 2 lr_T 5 lr_d_2_5_0 := jc0 (nl_not := 0) (nl_bin := 2) (next_not := []) (next_bin := lr_d_2_4) (nx_not := []) (nx_bin := lr_x_2_4) (fx0 lr_P 136 [13973262547769613056,8476949840400150,17371228261031351311,89705856046403648,337757754954496,77407110291329507,12768549442530893568,3544338486725189886,17370718022376037889,7787263616221380640,3957216397757967]) lr_cfg (fun _ => kh0 1 lr_T 5) (fun _ => lr_l_2_4) rfl lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5_1 : LLN := [[w165,w2,w140,w29,w91,w130],[w2,w156,w126,w24,w130],[w125,w2,w140,w166,w5,w24],[w125,w2,w140,w5,w138,w24],[w4,w125,w2,w140,w138,w24],[w4,w2,w140,w29,w167,w130],[w125,w2,w105,w5,w24,w168],[w4,w125,w2,w11,w126,w24],[w78,w125,w2,w11,w29,w91],[w78,w125,w2,w105,w29,w24],[w4,w125,w2,w147,w126,w24],[w18,w2,w105,w126,w24,w130],[w47,w2,w105,w126,w24,w130],[w4,w2,w169,w126,w24,w130],[w2,w170,w105,w5,w91,w130],[w93,w2,w105,w126,w24,w130],[w4,w2,w171,w126,w24,w130],[w125,w2,w105,w126,w24,w130],[w125,w2,w172,w5,w24,w91],[w125,w2,w105,w5,w91,w161]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_1 : qh0 2 lr_T 5 lr_d_2_5_1 := jc0 (nl_not := 0) (nl_bin := 2) (next_not := []) (next_bin := lr_d_2_4) (nx_not := []) (nx_bin := lr_x_2_4) (fx0 lr_P 134 [16274842473006699264,3674958268274372609,865320234385681,1085648990557508571,2139211063995924500,12683279016271102193,1153343793760633117,2139227500479973377,15780753904810440705,1430737380669653009,235]) lr_cfg (fun _ => kh0 1 lr_T 5) (fun _ => lr_l_2_4) rfl lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5_2 : LLN := [[w125,w2,w3,w105,w126,w24],[w4,w125,w2,w105,w126,w24],[w125,w2,w11,w105,w126,w24],[w125,w2,w173,w105,w5,w91],[w125,w2,w105,w29,w5,w91],[w125,w2,w105,w126,w5,w24],[w125,w2,w105,w126,w24,w91],[w125,w2,w105,w126,w24],[w4,w125,w2,w150,w126,w24],[w4,w125,w2,w174,w126,w24],[w175,w2,w105,w126,w24,w130],[w2,w105,w126,w24,w130,w176],[w2,w173,w105,w126,w24,w130],[w2,w177,w105,w126,w24,w130],[w2,w105,w126,w178,w24,w130],[w2,w105,w126,w24,w179,w130],[w180,w2,w105,w126,w24,w130],[w2,w105,w181,w126,w24,w130],[w2,w105,w126,w182,w24,w130],[w4,w2,w11,w183,w126,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_2 : qh0 2 lr_T 5 lr_d_2_5_2 := jc0 (nl_not := 0) (nl_bin := 2) (next_not := []) (next_bin := lr_d_2_4) (nx_not := []) (nx_bin := lr_x_2_4) (fx0 lr_P 128 [5025867937722368,12683565757146144176,5380666343494429,207688791983460827,16208754126573474048,5025892079360768,80413906837822224,72358701311204784,4817717890650587,2270491528204763]) lr_cfg (fun _ => kh0 1 lr_T 5) (fun _ => lr_l_2_4) rfl lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5_3 : LLN := [[w125,w2,w105,w5,w138,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_3 : qh0 2 lr_T 5 lr_d_2_5_3 := jc0 (nl_not := 0) (nl_bin := 2) (next_not := []) (next_bin := lr_d_2_4) (nx_not := []) (nx_bin := lr_x_2_4) (fx0 lr_P 7 [278922517248]) lr_cfg (fun _ => kh0 1 lr_T 5) (fun _ => lr_l_2_4) rfl lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5 : LLN := ((lr_d_2_5_0 ++ lr_d_2_5_1) ++ (lr_d_2_5_2 ++ lr_d_2_5_3))
theorem lr_l_2_5 : qh0 2 lr_T 5 lr_d_2_5 := (zh0 (zh0 lr_l_2_5_0 lr_l_2_5_1) (zh0 lr_l_2_5_2 lr_l_2_5_3))
def lr_x_2_5 := p9 lr_d_2_5
theorem lr_n_2_5 : 61 = lr_d_2_5.length := rfl
def lr_d_2_6_0 : LLN := [[w4,w2,w150,w5,w184,w130],[w4,w2,w185,w5,w184,w130],[w2,w186,w53,w5,w24,w91],[w4,w2,w186,w140,w5,w24],[w4,w2,w187,w147,w5,w24,w130],[w4,w2,w186,w3,w126,w5,w24],[w18,w73,w11,w5,w24,w91,w130],[w2,w188,w3,w5,w24,w91,w130],[w2,w134,w11,w5,w24,w91,w130],[w2,w143,w3,w126,w5,w24,w130],[w4,w125,w2,w134,w11,w5,w24],[w4,w2,w134,w186,w11,w5,w24],[w4,w2,w187,w105,w5,w24,w130],[w4,w2,w187,w11,w5,w189,w130],[w4,w2,w11,w190,w24,w130],[w4,w2,w186,w105,w5,w24],[w4,w2,w191,w3,w5,w24,w130],[w4,w2,w191,w11,w5,w24,w130],[w4,w125,w2,w3,w29,w5,w192],[w4,w125,w2,w3,w193,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_0 : qh0 2 lr_T 6 lr_d_2_6_0 := jc0 (nl_not := 6) (nl_bin := 61) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 190 [17488831956022059025,16068862381702321408,16999714225279647536,8915925818857873715,17675314694555033617,1152948580399513888,1369375835517946387,73412266186287873,216475160698028337,109405890289865008,4841278563955457,1386472831966067541,1418654786249902929,77423211117097008,78080]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_1 : LLN := [[w4,w2,w194,w3,w5,w24,w130],[w4,w125,w2,w3,w5,w195,w24],[w125,w2,w53,w5,w52,w24,w91],[w2,w105,w5,w24,w91,w130],[w2,w53,w126,w52,w24,w130],[w4,w47,w2,w140,w52,w24,w130],[w4,w125,w2,w140,w52,w24,w130],[w4,w125,w2,w140,w52,w24],[w4,w125,w2,w105,w5,w24],[w4,w2,w140,w52,w182,w24,w130],[w125,w2,w196,w53,w5,w24,w91],[w4,w125,w2,w53,w5,w91,w161],[w4,w125,w2,w140,w5,w24,w91],[w4,w125,w2,w53,w29,w5,w91],[w4,w125,w2,w53,w126,w5,w24],[w4,w2,w140,w29,w91,w130],[w4,w2,w140,w126,w24,w130],[w2,w53,w5,w91,w157,w130],[w18,w53,w5,w91,w122,w130],[w18,w2,w140,w5,w24,w91,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_1 : qh0 2 lr_T 6 lr_d_2_6_1 := jc0 (nl_not := 6) (nl_bin := 61) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 235 [1369095640710316289,16209597526318166017,135446483162921851,1084905202789709232,78468576272363531,78174243183452400,76586220440786627,77140711126610718,1531493327539264286,1435453043273460784,5325020360348081,7634742254965043,1377732057617215979,16227313958346690427,2374602391757582337,135445539185237835,13483596257030014128,14374138511294531,12683876179983577524,13091972671285182142,2447061740353159205]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_2 : LLN := [[w18,w2,w53,w29,w5,w91,w130],[w2,w197,w5,w24,w91,w130],[w2,w53,w5,w198,w24,w91],[w2,w53,w5,w24,w91,w149],[w93,w53,w5,w91,w122,w130],[w2,w140,w5,w91,w122,w130],[w2,w53,w136,w5,w91,w130],[w93,w2,w140,w5,w24,w91,w130],[w93,w2,w57,w53,w5,w91,w130],[w93,w2,w109,w53,w5,w24,w130],[w93,w2,w53,w29,w5,w91,w130],[w2,w53,w5,w24,w91,w199],[w2,w53,w5,w91,w161,w130],[w125,w2,w140,w5,w24,w91,w130],[w125,w2,w53,w5,w200,w24,w91],[w125,w2,w53,w5,w91,w161],[w125,w2,w53,w5,w24,w91,w201],[w125,w2,w140,w5,w24,w91],[w125,w2,w53,w29,w5,w91],[w125,w2,w53,w5,w24,w91,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_2 : qh0 2 lr_T 6 lr_d_2_6_2 := jc0 (nl_not := 6) (nl_bin := 61) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 269 [17294419749965523712,8465393708413197,3741342302232881954,6610082878363656448,14708758449742408448,16999700302518795099,6582884969234567475,12683279334385790978,6571298200788882869,4611987164017393755,3464872435595852578,12754496466214977811,89703661163381054,2594409745758268331,135446552150807282,16933635460773432352,12804860653782250475,3675037744040884149,1640413075078492177,1386755406461371121,13237257026511224497,3594119828667564071,18239335452659278110,2215403645899976480,15129314612005114673,14622479203961135]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_3 : LLN := [[w125,w2,w53,w126,w5,w24,w91],[w125,w2,w53,w5,w24,w91,w164],[w165,w2,w140,w5,w24,w91,w130],[w2,w162,w140,w5,w91,w130],[w2,w202,w140,w5,w24,w91,w130],[w2,w140,w29,w5,w91,w130],[w2,w140,w29,w91,w130],[w2,w140,w126,w24,w91,w130],[w2,w140,w178,w5,w24,w91,w130],[w2,w140,w5,w24,w179,w91,w130],[w2,w163,w5,w24,w91,w130],[w2,w53,w126,w24,w164,w130],[w2,w156,w5,w24,w91,w130],[w4,w2,w140,w5,w24,w157,w130],[w4,w2,w53,w29,w5,w157,w130],[w4,w18,w140,w5,w24,w122,w130],[w4,w18,w2,w140,w29,w24,w130],[w18,w2,w53,w5,w138,w24,w130],[w2,w143,w140,w5,w24,w130],[w4,w2,w159,w140,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_3 : qh0 2 lr_T 6 lr_d_2_6_3 := jc0 (nl_not := 6) (nl_bin := 61) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 242 [3672612099713002240,229581286704147200,3535339311174062896,21210828950737182,3679778446184026419,13029465342338596881,135445540419728821,17442260018795169264,2375003064873574290,279560728495584328,4925630998023239088,1230380041227022384,6557274119623155952,16999681610427839295,17705957941494333921,12682665638500172018,2247030525378929397,3683575151003374384,6105021455275440,77664005205721363,17100168961461387355,805864177684228939]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_4 : LLN := [[w4,w2,w140,w136,w5,w24,w130],[w4,w2,w140,w136,w24,w130],[w4,w2,w140,w5,w24,w149],[w4,w2,w140,w5,w24,w161,w130],[w4,w125,w2,w163,w5,w24,w130],[w4,w125,w2,w196,w140,w5,w24],[w4,w125,w2,w160,w5,w24],[w4,w125,w2,w140,w5,w24,w161],[w4,w125,w2,w162,w140,w5,w24],[w4,w125,w2,w140,w29,w5,w24],[w4,w125,w2,w140,w29,w24],[w4,w125,w2,w53,w5,w138,w24],[w125,w2,w53,w5,w138,w24],[w4,w125,w2,w163,w5,w24],[w4,w2,w140,w5,w24,w167,w130],[w4,w165,w2,w140,w29,w24,w130],[w2,w140,w166,w5,w24,w130],[w4,w2,w140,w5,w24,w203,w130],[w2,w140,w5,w138,w24,w130],[w4,w2,w140,w138,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_4 : qh0 2 lr_T 6 lr_d_2_6_4 := jc0 (nl_not := 6) (nl_bin := 61) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 226 [2175239812679938817,1457850298525876241,17679818220948566017,5913044954421330208,1385999278267379713,18424528706445893649,1099721296050132354,1523048175746744338,16145916968880509696,18167275698188587825,1435241042609254176,2167144834444354545,3593892072576513567,3463847913631453470,3459294475461526291,3675206668226261009,12359148683530416913,9273345544761364,12341464138510111203,16425894486488580113,72]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_5 : LLN := [[w2,w140,w5,w24,w204,w130],[w205,w2,w53,w5,w138,w24,w130],[w2,w206,w3,w5,w24,w168,w130],[w4,w125,w2,w3,w5,w168,w161],[w4,w125,w2,w11,w5,w24,w168],[w4,w125,w2,w3,w29,w5,w168],[w4,w125,w2,w3,w126,w5,w24],[w2,w105,w5,w24,w168,w130],[w4,w2,w11,w126,w24,w130],[w2,w207,w3,w5,w24,w91,w130],[w93,w2,w77,w5,w24,w91,w130],[w78,w125,w2,w3,w5,w91,w161],[w78,w125,w2,w11,w5,w24,w91],[w78,w125,w2,w3,w29,w5,w91],[w78,w2,w11,w29,w91,w130],[w4,w2,w207,w11,w5,w24,w130],[w78,w2,w143,w11,w5,w24,w130],[w78,w47,w2,w105,w5,w24,w130],[w78,w125,w2,w105,w5,w24,w130],[w78,w125,w2,w105,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_5 : qh0 2 lr_T 6 lr_d_2_6_5 := jc0 (nl_not := 6) (nl_bin := 61) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 194 [13037337081067725568,986388649119494170,81362842548240659,1152940468295766784,15780635020936347923,9823465348519769051,135422453895601755,3463333070450427056,2786321976381845521,122738418837028865,3530824044884595456,135422453914493425,85586091456087216,78883443844400308,89421088184865755,6048636930431770641,1327]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_6 : LLN := [[w78,w4,w125,w2,w11,w29,w24],[w78,w125,w2,w3,w5,w138,w24],[w78,w2,w105,w29,w24,w130],[w78,w2,w105,w5,w182,w24,w130],[w4,w2,w11,w5,w24,w208,w130],[w78,w2,w11,w5,w24,w204,w130],[w4,w125,w2,w147,w5,w24,w91],[w4,w125,w2,w3,w126,w52,w24],[w4,w2,w147,w126,w24,w130],[w2,w143,w147,w5,w24,w130],[w125,w2,w3,w109,w5,w52,w24],[w4,w18,w209,w11,w5,w24,w130],[w4,w125,w209,w11,w5,w24],[w4,w2,w210,w11,w5,w24,w130],[w2,w211,w5,w24,w91,w130],[w4,w2,w212,w11,w5,w24,w130],[w4,w125,w2,w211,w5,w24],[w2,w213,w3,w5,w24,w91,w130],[w2,w99,w3,w29,w5,w91,w130],[w2,w206,w3,w29,w5,w91,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_6 : qh0 2 lr_T 6 lr_d_2_6_6 := jc0 (nl_not := 6) (nl_bin := 61) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 199 [5976627591213219857,78284202205781039,1106560597326937520,1242342690741662907,3459128456783074480,4557907886805696529,1603247319871914006,18090824119651212801,17654129450034462819,12813141372555250432,15046527523594752023,3472298219123453952,5574049092950228993,76582097293886635,1369944541281510174,986358769025484289,305]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_7 : LLN := [[w2,w206,w3,w126,w5,w24,w130],[w18,w2,w105,w5,w24,w91,w130],[w4,w18,w2,w11,w126,w24,w130],[w47,w2,w105,w5,w24,w91,w130],[w4,w2,w169,w5,w24,w91,w130],[w4,w47,w2,w11,w126,w24,w130],[w2,w105,w5,w91,w122,w130],[w93,w2,w105,w5,w24,w91,w130],[w4,w2,w171,w5,w24,w91,w130],[w4,w93,w2,w11,w126,w24,w130],[w4,w93,w2,w174,w5,w24,w130],[w2,w214,w3,w5,w24,w91,w130],[w125,w2,w105,w5,w24,w91,w130],[w4,w125,w2,w11,w126,w24,w130],[w125,w2,w214,w3,w5,w24,w91],[w125,w2,w196,w11,w5,w24,w91],[w4,w125,w2,w215,w5,w24,w91],[w4,w125,w2,w3,w5,w216,w24],[w4,w125,w2,w11,w5,w91,w161],[w125,w2,w3,w105,w5,w24,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_7 : qh0 2 lr_T 6 lr_d_2_6_7 := jc0 (nl_not := 6) (nl_bin := 61) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 188 [77646411661905328,4539927492076460891,104699899871428959,76562371551695152,1386472823949587450,15057041375594870193,9228224937882660943,17870585687394179931,15416190548364497365,3471019675524077583,17703669091836891440,216317849214386563,102194317639024915,1230327128117023488,15780618819475681280,75830730211603]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_8 : LLN := [[w4,w125,w2,w11,w3,w126,w24],[w4,w125,w2,w105,w5,w24,w91],[w125,w2,w11,w105,w5,w24,w91],[w125,w2,w105,w5,w24,w91],[w4,w125,w2,w11,w29,w5,w91],[w4,w125,w2,w11,w126,w5,w24],[w4,w125,w2,w11,w126,w24,w91],[w4,w125,w2,w11,w126,w24],[w4,w125,w2,w150,w5,w24,w91],[w4,w125,w2,w3,w126,w24,w23],[w4,w125,w2,w3,w126,w24,w164],[w4,w125,w2,w174,w5,w24,w91],[w2,w3,w105,w126,w24,w130],[w4,w2,w105,w126,w24,w130],[w2,w11,w173,w5,w91,w130],[w2,w11,w105,w126,w24,w130],[w175,w2,w105,w5,w24,w91,w130],[w2,w105,w5,w24,w91,w130,w176],[w2,w173,w105,w5,w24,w91,w130],[w2,w173,w105,w5,w91,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_8 : qh0 2 lr_T 6 lr_d_2_6_8 := jc0 (nl_not := 6) (nl_bin := 61) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 227 [15780643555540803073,5553287641662157075,16227555616493690653,17960105819299460337,17379672441931321172,1535466957398880147,16230411302417272832,558714853512945,3535325807606165779,8012737996103096143,16205915389198073886,9533990669276528049,13668426074440752040,17704974737718910493,1288265839976340352,740195957920043825,430269694358575902,77646413963175354,5039529167818022747,1154433723955141392,9322257719228218801,308660]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_9 : LLN := [[w2,w177,w105,w5,w24,w91,w130],[w2,w105,w29,w5,w91,w130],[w2,w105,w126,w5,w24,w130],[w2,w105,w126,w24,w91,w130],[w2,w105,w126,w24,w130],[w2,w105,w178,w5,w24,w91,w130],[w2,w105,w5,w182,w24,w91,w130],[w2,w105,w5,w24,w179,w91,w130],[w4,w2,w11,w217,w5,w24,w130],[w4,w2,w11,w183,w5,w24,w91],[w4,w2,w11,w218,w126,w24,w130],[w4,w2,w11,w126,w178,w24,w130],[w4,w2,w11,w126,w24,w179,w130],[w4,w180,w2,w11,w126,w24,w130],[w4,w2,w11,w126,w24,w130,w176],[w4,w2,w11,w126,w24,w130,w219],[w4,w2,w11,w181,w126,w24,w130],[w4,w2,w11,w126,w182,w24,w130],[w4,w2,w150,w126,w24,w130],[w4,w2,w174,w126,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_9 : qh0 2 lr_T 6 lr_d_2_6_9 := jc0 (nl_not := 6) (nl_bin := 61) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 231 [13668431874179193600,9841479747015749917,1239353958426762052,2187491942500089600,17484149095249999,6578434577695592283,2170099159170371419,6589880882331606784,6194055549301422143,17707695630849564507,598698456809233315,1242343290377933787,109213600930418433,76561294051840768,9579174068347075512,4948833403404684,6772450451759121,1729400948949712913,76842799084933376,9561144075290221119,8463903364546351,62007736395]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_10 : LLN := [[w2,w220,w3,w126,w5,w24,w130],[w2,w3,w166,w126,w5,w24,w130],[w4,w2,w221,w3,w5,w24,w130],[w4,w2,w105,w5,w24,w157,w130],[w4,w2,w3,w109,w5,w157,w130],[w2,w3,w109,w5,w157,w130],[w4,w18,w105,w5,w24,w122,w130],[w4,w2,w188,w11,w5,w24,w130],[w2,w143,w105,w5,w24,w130],[w2,w143,w222,w5,w24,w130],[w2,w188,w143,w11,w5,w24,w130],[w2,w143,w223,w5,w24,w130],[w2,w143,w224,w5,w24,w130],[w2,w143,w11,w5,w24,w189,w130],[w2,w143,w150,w5,w24,w130],[w4,w47,w105,w5,w24,w122,w130],[w4,w47,w2,w156,w5,w24,w130],[w4,w2,w3,w170,w5,w24,w130],[w4,w2,w11,w170,w5,w24,w130],[w4,w2,w170,w105,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_10 : qh0 2 lr_T 6 lr_d_2_6_10 := jc0 (nl_not := 6) (nl_bin := 61) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 212 [4617052737368166416,1430738659554897946,16141728116551801603,9152141339987423505,72439157879582736,15842274806898311187,5021765057889964339,15833442433592660224,4617035212469351614,11457176362772660299,13975990225987109104,1173270627658764595,77458399716978992,13924480323615257808,6837868143055111,1430737391241401307,355806205555332048]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_11 : LLN := [[w4,w2,w105,w136,w5,w24,w130],[w4,w2,w105,w5,w24,w149],[w4,w2,w214,w11,w5,w24,w130],[w4,w2,w105,w5,w24,w161,w130],[w4,w125,w2,w3,w5,w24,w225],[w4,w125,w2,w214,w11,w5,w24],[w4,w125,w2,w196,w105,w5,w24],[w4,w125,w2,w172,w5,w24],[w4,w125,w2,w105,w5,w24,w161],[w4,w125,w2,w173,w105,w5,w24],[w4,w125,w2,w105,w29,w5,w24],[w4,w125,w2,w11,w5,w138,w24],[w4,w125,w2,w3,w226,w5,w24],[w125,w2,w3,w226,w109,w5,w24],[w125,w2,w3,w109,w5,w227,w24],[w4,w125,w2,w156,w5,w24],[w4,w2,w105,w5,w24,w228,w130],[w2,w173,w166,w105,w5,w24,w130],[w4,w2,w105,w5,w24,w229,w130],[w2,w105,w5,w138,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_11 : qh0 2 lr_T 6 lr_d_2_6_11 := jc0 (nl_not := 6) (nl_bin := 61) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 192 [4879310501698305,1537333859710131163,12748305001537941552,1369938793573908821,12817263316485337089,15780636342713793981,15077401741388409619,9651550293100664305,1238489975097652527,2860121114444822623,7796012480172462080,1239576056604725713,801381090036690939,4445079225823727707,135446483162894001,6607050814182163952]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_12 : LLN := [[w2,w105,w5,w24,w204,w130],[w2,w11,w230,w5,w24,w130],[w4,w2,w11,w231,w5,w24,w130],[w232,w2,w109,w53,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_12 : qh0 2 lr_T 6 lr_d_2_6_12 := jc0 (nl_not := 6) (nl_bin := 61) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 46 [13164023777553275648,1382906215881460550,85849955944583169,205614021149003]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def lr_d_2_6 : LLN := (((lr_d_2_6_0 ++ (lr_d_2_6_1 ++ lr_d_2_6_2)) ++ (lr_d_2_6_3 ++ (lr_d_2_6_4 ++ lr_d_2_6_5))) ++ ((lr_d_2_6_6 ++ (lr_d_2_6_7 ++ lr_d_2_6_8)) ++ ((lr_d_2_6_9 ++ lr_d_2_6_10) ++ (lr_d_2_6_11 ++ lr_d_2_6_12))))
set_option maxRecDepth 16384 in
theorem lr_l_2_6 : qh0 2 lr_T 6 lr_d_2_6 := (zh0 (zh0 (zh0 lr_l_2_6_0 (zh0 lr_l_2_6_1 lr_l_2_6_2)) (zh0 lr_l_2_6_3 (zh0 lr_l_2_6_4 lr_l_2_6_5))) (zh0 (zh0 lr_l_2_6_6 (zh0 lr_l_2_6_7 lr_l_2_6_8)) (zh0 (zh0 lr_l_2_6_9 lr_l_2_6_10) (zh0 lr_l_2_6_11 lr_l_2_6_12))))
def lr_x_2_6 := p9 lr_d_2_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_2_6 : 244 = lr_d_2_6.length := by decide +kernel
def lr_d_2_7_0 : LLN := [[w4,w2,w11,w5,w24,w184,w130],[w4,w2,w3,w29,w5,w184,w130],[w4,w2,w3,w5,w184,w23,w130],[w4,w2,w3,w233,w5,w24,w130],[w4,w2,w11,w5,w184,w130],[w4,w2,w3,w233,w5,w184,w130],[w4,w2,w3,w5,w184,w234,w130],[w4,w2,w235,w5,w24,w130],[w9,w4,w2,w11,w5,w24,w189,w130],[w9,w4,w2,w11,w29,w5,w24,w130],[w4,w2,w3,w5,w236,w24,w130],[w9,w4,w2,w150,w5,w24,w130],[w2,w73,w53,w5,w24,w91,w130],[w4,w18,w73,w53,w5,w24,w130],[w4,w2,w134,w53,w5,w24,w130],[w4,w2,w186,w53,w5,w24],[w4,w2,w73,w140,w5,w24,w130],[w4,w2,w134,w3,w52,w24,w130],[w4,w2,w187,w3,w5,w52,w24,w130],[w4,w2,w186,w3,w5,w52,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_0 : qh0 2 lr_T 7 lr_d_2_7_0 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 542 [4367084392836882449,4439237194899215301,7753909384718584843,13835360631733096844,12959423632352568027,1383132926357647547,17445585284622189361,12734970348563139492,2162029850531343202,1958298572064633617,13142299807320936948,1239367312414388673,14212326624373462272,13165547105842576467,7713271548945841497,1382906214645197723,2428234966442045441,12731871519197878559,30518118612599058,11885592239737950431,12875997759624920331,6124914404468265649,6293565334767352965,9765919144778577259,221520882293245831,13001913083677397176,13835587139921842352,13887165293007233755,13958452757945045936,12875792516605025809,3116757791486949250,936836748574272365,13524311747743968013,2603726735524803108,13496105768687117378,16937208067548466107,16306167239928787947,1386755412090492081,4272546477053730817,16941980036825724084,3369450041332806635,5438970984381750094,77889110441442335,12818651987900944592,6144400093807856468,3459077122467569645,15141770454966386691,2271091850816262172,2384311594430501291,8915768965000338238,10]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_1 : LLN := [[w4,w2,w73,w147,w5,w24,w130],[w4,w18,w73,w3,w5,w24,w91,w130],[w4,w2,w134,w3,w5,w24,w91,w130],[w4,w2,w187,w3,w5,w91,w130],[w4,w2,w186,w3,w5,w24,w91],[w4,w2,w73,w3,w126,w5,w24,w130],[w18,w73,w3,w5,w24,w91,w130],[w93,w73,w3,w5,w24,w91,w130],[w2,w134,w3,w5,w24,w91,w130],[w2,w143,w3,w5,w24,w91,w130],[w2,w73,w11,w5,w24,w91,w130],[w2,w73,w3,w126,w5,w24,w91,w130],[w4,w18,w134,w73,w3,w5,w24,w130],[w4,w18,w3,w5,w24,w237,w130],[w4,w18,w73,w11,w3,w5,w24,w130],[w4,w18,w73,w11,w5,w24,w130],[w4,w125,w2,w134,w3,w5,w24],[w4,w125,w2,w73,w11,w5,w24],[w4,w2,w134,w186,w3,w5,w24],[w4,w2,w134,w73,w11,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_1 : qh0 2 lr_T 7 lr_d_2_7_1 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 397 [4841149916053521,2259915362106975573,1369323076722017627,6922367085273303809,1224997977457960122,2748396860301456128,2441288814411031618,14577056116435303210,3531050917996313522,14990797550493744129,12514659068703408336,941564359597668811,11595308897110523917,2167128635944516265,17446747846370010624,135445539176106930,2448474633094148704,14990824697074305604,6786643292641558736,13446416820630510187,1238772267662759129,15204641225767516880,8939982939267011328,3660420786290812,3674951645421182995,831032753762140177,1382608598350261659,15123734388431068705,15123106321957108657,11190633982648647888,3459069410615972309,2174308304622394883,3408322750294281243,9436619023628185624]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_2 : LLN := [[w4,w2,w134,w206,w3,w5,w24,w130],[w4,w2,w238,w134,w3,w5,w24,w130],[w4,w2,w134,w3,w5,w24,w239,w130],[w4,w2,w3,w5,w24,w239,w130],[w4,w2,w134,w11,w3,w5,w24,w130],[w4,w2,w134,w11,w5,w24,w130],[w4,w2,w187,w11,w5,w24,w130],[w4,w2,w187,w3,w5,w23,w130],[w4,w2,w11,w5,w24,w237,w130],[w4,w2,w3,w190,w5,w24,w130],[w4,w2,w186,w73,w11,w5,w24],[w4,w2,w186,w11,w5,w24],[w4,w2,w186,w3,w5,w24,w23],[w4,w2,w73,w3,w5,w24,w189,w130],[w4,w2,w73,w105,w5,w24,w130],[w4,w2,w73,w11,w5,w24,w189,w130],[w4,w2,w240,w3,w5,w24,w130],[w4,w2,w73,w150,w5,w24,w130],[w4,w18,w2,w3,w5,w24,w192,w130],[w4,w241,w2,w3,w5,w24,w192,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_2 : qh0 2 lr_T 7 lr_d_2_7_2 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 436 [216192711081702145,14628556918259511315,7255302509004185617,2356421371890899755,12736200637731160500,1382608590314123459,6159569474142556161,5587958933784412463,12970385837569146897,4921683721086540617,1180188443666580600,3045559377663692801,1226683274573595851,815155996385292768,11199139258634555589,2747196949032468757,12877148066405878846,3673597215420865,17666666226868621619,5842070179086128514,7756787983772392277,11199140235576784285,13784722604548660075,11694497006364786974,13775644796673727483,3462425320269525710,77918827793629233,5764910153907359952,6103867697151691605,937124287162438703,1352544378366734640,13357677676702412801,12989009201427758260,58775498352869810,17641924457306067760,5245990703343727373,3458788072457260331,2462091493692534801,9687470552842257]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_3 : LLN := [[w4,w125,w2,w3,w5,w24,w192],[w4,w2,w3,w29,w5,w192,w130],[w4,w2,w3,w193,w5,w24,w130],[w4,w2,w242,w3,w5,w24,w130],[w1,w2,w206,w3,w5,w24,w130],[w4,w2,w243,w3,w5,w24,w130],[w1,w2,w143,w3,w5,w24,w130],[w1,w4,w125,w2,w3,w29,w5,w24],[w1,w4,w125,w2,w3,w5,w24,w23],[w4,w2,w3,w5,w195,w24,w130],[w2,w53,w5,w52,w24,w91,w130],[w4,w47,w2,w53,w5,w52,w24,w130],[w4,w125,w2,w53,w5,w52,w24,w130],[w4,w125,w2,w53,w5,w52,w24],[w4,w2,w140,w52,w24,w130],[w4,w2,w105,w5,w24,w130],[w4,w2,w53,w5,w52,w182,w24,w130],[w4,w18,w2,w53,w5,w24,w91,w130],[w4,w93,w2,w53,w5,w24,w91,w130],[w4,w125,w2,w53,w5,w24,w91,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_3 : qh0 2 lr_T 7 lr_d_2_7_3 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 464 [2462257463529037841,13821478889686047532,1233424583725363963,12984707059265048883,14988282136339943808,4662264421679215714,1239402496786547126,5054077555756382976,13668426067887266603,3895035472016257037,76562384996481826,2477593613257741104,2025323011489086276,77458399717036447,4765229674592674336,18387952297914210875,1287943942779703602,4878594673166458369,7233576721758482971,7812676541933952027,9635526109985505761,16424880421783748443,14707449357257098331,17890631989212393489,1945955530497420276,12817264245266404344,4896012126612831934,13812891883604736795,3674957067744690943,6103931470090431596,1438125334600308555,141071222421616757,6124914407653441553,8463588628331070405,9764851123141433013,14117379507426396039,6833143437525270,12804495378808378347,5424023986273063460,13114785489919026859,66458103896067108]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_4 : LLN := [[w4,w125,w2,w53,w5,w24,w91],[w4,w2,w140,w5,w24,w91,w130],[w4,w2,w53,w29,w5,w91,w130],[w4,w2,w53,w126,w5,w24,w130],[w4,w2,w53,w178,w5,w24,w91,w130],[w4,w2,w53,w5,w24,w179,w91,w130],[w18,w2,w53,w5,w24,w91,w130],[w2,w53,w5,w244,w24,w91,w130],[w2,w53,w5,w24,w91,w122,w130],[w2,w53,w5,w91,w122,w130],[w93,w2,w53,w5,w24,w91,w130],[w2,w53,w5,w24,w91,w237,w130],[w125,w2,w53,w5,w24,w91,w130],[w125,w2,w53,w5,w24,w91],[w2,w140,w5,w24,w91,w130],[w2,w53,w29,w5,w91,w130],[w2,w53,w5,w24,w91,w23,w130],[w2,w53,w126,w5,w24,w91,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_4 : qh0 2 lr_T 7 lr_d_2_7_4 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 582 [17446403166688108561,13960946786273206883,2592876909603791396,135422655323942991,13021226209426846656,5436959574911599701,15417146098028165195,3539476020301713112,6578426879992135955,9317748910085786491,4841226669588497,1971419906342935366,5575257650197366002,77421768020509110,4517144256396969142,13741011108289184017,12805047772975600446,2716457943122543605,2248687859524587355,14068891949147820529,13092568513155831494,2429053989002506027,57427430883045956,12686093838535879659,6578265800067888197,14705925905698210395,49805751600540416,1089353511002763842,1102554134574552317,2716148196913666893,13740483640504818470,12370010604283237182,6569838945494129435,8426902422791334207,16227573276899409519,6567851506526854945,1955039818705211067,16227573277400024159,6564917511466364929,13141447414868194655,13960245939831682999,16227573277400023484,5727201608936960433,2457595070517801401,13545837826171453979,6878679156444101884,16068876532629645304,17676447417371691984,18155290917146155813,17598365860783410011,6559200062891318071,1291384104931882420,17704863042077987123,16457294306776668981,8888798681243793906,16227573276901866331,5023588507741848369,6585868263064820548,16227333587303713819,13453580706552852481,13133722792262890932,98547645633]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_5 : LLN := [[w2,w53,w5,w24,w91,w164,w130],[w2,w53,w178,w5,w24,w91,w130],[w2,w53,w5,w24,w179,w91,w130],[w4,w2,w206,w53,w5,w24,w130],[w4,w2,w53,w5,w24,w157,w130],[w4,w18,w53,w5,w24,w122,w130],[w4,w18,w2,w140,w5,w24,w130],[w4,w18,w2,w53,w29,w5,w24,w130],[w4,w2,w197,w5,w24,w130],[w4,w2,w53,w5,w198,w24],[w4,w2,w143,w53,w5,w24,w130],[w2,w143,w53,w5,w24,w130],[w4,w47,w2,w140,w5,w24,w130],[w4,w2,w140,w5,w24,w122,w130],[w4,w2,w53,w136,w5,w24,w130],[w4,w2,w53,w5,w24,w149],[w4,w2,w196,w53,w5,w24,w130],[w4,w2,w53,w5,w24,w161,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_5 : qh0 2 lr_T 7 lr_d_2_7_5 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 551 [488290782599179008,6595668655967679920,14707374232010668383,12682665634827070208,5167793091089668897,16933568462504794971,1955039082792956907,13238254902132657947,13668426041272976817,2644211120209837757,17013274781941019234,3679779458891387211,1953237774506863360,5328808735122292628,16999681295415712578,2663230469817766195,3593891340823789378,3816647528699400478,17895208070635863021,3596968806572748151,8008701015496027905,2306145640086765842,13509589112468631406,77914524665494509,6871966434071592624,12807031734917672480,1707348574347179963,2306145644398579713,12988986214341430050,21370225647989683,4763401104759974673,5412836995674415540,5640089225739519051,1233476132578544411,4968867548818093056,1508122333201057668,6125091159336169473,11480897554478331317,17104342755154850902,1289133312909072767,17448112978613395457,13349178953493855201,1386755398418218689,17504486941293158401,13524797553773215532,1080883131010101943,12826270653450273020,13007719212421923364,13740483635175629348,17704406662522147646,13231429808425317973,2484609836592378807,236]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_6 : LLN := [[w4,w125,w2,w140,w5,w24,w130],[w4,w125,w2,w53,w5,w24,w23,w130],[w4,w125,w2,w196,w53,w5,w24],[w4,w125,w2,w53,w5,w200,w24],[w4,w125,w2,w53,w5,w24,w161],[w4,w125,w2,w140,w5,w24],[w4,w125,w2,w53,w29,w5,w24],[w4,w125,w2,w53,w5,w24,w23],[w4,w165,w2,w140,w5,w24,w130],[w4,w2,w162,w140,w5,w24,w130],[w4,w2,w202,w140,w5,w24,w130],[w4,w2,w140,w29,w5,w24,w130],[w4,w2,w140,w29,w24,w130],[w4,w2,w140,w178,w5,w24,w130],[w4,w2,w140,w5,w182,w24,w130],[w4,w2,w53,w5,w138,w24,w130],[w2,w53,w5,w138,w24,w130],[w4,w2,w163,w5,w24,w130],[w4,w2,w53,w5,w245,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_6 : qh0 2 lr_T 7 lr_d_2_7_6 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 586 [13021313971132686353,17117857412542321654,15136593870295899976,3548467077071167422,2162043113520988592,2454800360259255311,18135076039223239666,16999714208513739899,1982990876211440691,13525381769174368697,1239593717510250423,13025136864095366123,13239069077776347575,5841699909683623867,4610380004693727647,18153442672184344401,11483851315316695021,2162044186269253563,8919926692669156331,13236565561630260351,13510595430043056929,1239593717510248383,12834127660718710579,16145822460218438127,17831075514149838385,17115240909717683469,1233477292754051053,13782342476277003264,78888347685745999,11490735781246526238,14442187407797179570,1239353233199145208,5438114047550244608,4270660883938818548,3674956477514681416,9294392651857002977,4031870605765243975,2373929706803491343,17817431192334367615,3674993371314538272,17098768069432901649,14420797399443238613,8463915957717496,15367545217171664747,12682445256957382366,5425479654625722046,13027209596190278747,17013302400996669940,17600069410514266880,14409183744205216566,4925631078063883452,77763748911405947,8668104555861450288,8679758874444253259,9491456989071354696,4905232626911108,5404339188817718251,17022282004522801995,102452038]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_7 : LLN := [[w4,w2,w53,w5,w24,w246,w130],[w4,w2,w53,w5,w24,w204,w130],[w2,w53,w5,w24,w204,w130],[w4,w18,w247,w3,w5,w24,w130],[w4,w2,w134,w3,w5,w24,w130],[w4,w2,w247,w11,w5,w24,w130],[w4,w18,w2,w3,w5,w24,w168,w130],[w4,w47,w2,w3,w5,w24,w168,w130],[w4,w248,w2,w3,w5,w24,w168,w130],[w4,w125,w2,w3,w5,w24,w168,w130],[w4,w125,w2,w3,w5,w24,w168],[w4,w2,w11,w5,w24,w168,w130],[w4,w2,w3,w29,w5,w168,w130],[w4,w2,w3,w126,w5,w24,w130],[w4,w2,w3,w178,w5,w24,w168,w130],[w4,w2,w3,w5,w182,w24,w168,w130],[w4,w2,w3,w5,w24,w249,w168,w130],[w78,w18,w2,w3,w5,w24,w91,w130],[w78,w47,w2,w3,w5,w24,w91,w130],[w78,w93,w2,w3,w5,w24,w91,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_7 : qh0 2 lr_T 7 lr_d_2_7_7 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 394 [14374138511294481,8897825864414443099,80714812328016699,5411919506387680944,4952026347159176206,13740489938209098555,4921056996706095934,16464303497400332729,14718999763169359031,1239334378509701580,5010604086666752,14637303520637943859,15114558311586603618,77458398656856348,5029765169325874768,17298660420627426133,1369113125170391834,17298660425094561537,12686974402142076391,3692389920266305970,2460304324666728929,2283764089806246031,14953270184896568833,13261984852860384600,2162036537886831072,6265147319563399953,4841223214928907,4254803176075380299,84191922006585530,3459077243727319808,84162191367930129,12876107769773626112,18251346568416334114,135050586601226257,159707]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_8 : LLN := [[w78,w125,w2,w3,w5,w24,w91,w130],[w78,w125,w2,w3,w5,w24,w91],[w78,w2,w11,w5,w24,w91,w130],[w78,w2,w3,w29,w5,w91,w130],[w78,w2,w3,w178,w5,w24,w91,w130],[w78,w2,w3,w5,w182,w24,w91,w130],[w78,w2,w3,w5,w24,w179,w91,w130],[w78,w2,w206,w3,w5,w24,w130],[w4,w2,w207,w3,w5,w24,w130],[w78,w2,w143,w3,w5,w24,w130],[w78,w4,w47,w2,w11,w5,w24,w130],[w78,w4,w125,w2,w11,w5,w24,w130],[w78,w4,w125,w2,w3,w5,w24,w161],[w78,w4,w125,w2,w11,w5,w24],[w78,w4,w125,w2,w3,w29,w5,w24],[w78,w2,w105,w5,w24,w130],[w78,w4,w2,w11,w29,w24,w130],[w78,w4,w2,w11,w5,w182,w24,w130],[w78,w2,w3,w5,w138,w24,w130],[w4,w2,w3,w5,w24,w208,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_8 : qh0 2 lr_T 7 lr_d_2_7_8 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 400 [1351011164457467905,13484366561933475329,18119941107970155260,5425993255222370321,17343564917344938923,1239353143022062470,16102323901317233664,3458785097567744880,4616491984135700497,15780632387317215233,1941651773034004699,3459063585761834530,18104229232046506259,1097536127707013788,1153223522883691593,17601226366476562433,1481517474332013287,17622377187385737233,15352577697263982486,1086211939783138649,2167233403072521969,11321580037529088992,18425698320384587165,7057475967154294630,7563636466927999218,6124914407653441553,10877729619105871029,17836373868813441269,2162257156680218744,17345630751712870881,1114913040940666664,8604400243909390520,17947371473216929809,135445667758059400,1612487331456269248,17610393965045161473,4299971302179085200,120718476460]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_9 : LLN := [[w78,w2,w3,w5,w24,w204,w130],[w4,w125,w2,w3,w5,w52,w24,w91],[w4,w2,w147,w5,w24,w91,w130],[w4,w2,w3,w126,w52,w24,w130],[w4,w2,w3,w5,w250,w91,w130],[w4,w2,w3,w5,w138,w24,w130],[w2,w143,w3,w5,w52,w24,w130],[w4,w47,w2,w147,w5,w24,w130],[w4,w2,w147,w5,w24,w122,w130],[w4,w2,w3,w5,w251,w24,w130],[w4,w2,w3,w5,w52,w24,w149],[w4,w125,w2,w196,w3,w5,w52,w24],[w4,w125,w2,w3,w5,w52,w24,w161],[w4,w125,w2,w147,w5,w24],[w4,w125,w2,w60,w3,w5,w52,w24],[w2,w3,w109,w5,w52,w24,w130],[w4,w18,w209,w3,w5,w24,w130],[w4,w125,w209,w3,w5,w24],[w4,w2,w210,w3,w5,w24,w130],[w4,w2,w209,w11,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_9 : qh0 2 lr_T 7 lr_d_2_7_9 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 498 [5457236977637253137,1622896396437926980,12640183855881138176,16227346872522292407,6036296863308292097,795871367297716383,1288048193493839098,7944214159172224705,3593891381925029807,2621891324760038931,135445667758230219,5389438436816210880,76563125163666747,17447419950133592880,14924547242453519264,1383132980471112779,17349761112391438337,815185808609736713,1239367312437014543,6128080442949108469,1525643098553627916,7061663851690008065,13350397387440538146,1255497362932044225,13525084504916746752,14054625030139130551,14051232130107361558,80985296798289686,3457450952918905662,18148656702163385180,18108990997070162988,1153479906107980701,135028491542424624,7998412095579427102,11942051708803808187,936767997103065160,14637303520637943821,15046527568627771316,13509615387248111616,13330606391727705211,3674956861586242491,7118821182594429696,2075908858017680418,5764910094903988225,14668031525817109806,25252162847952720]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_10 : LLN := [[w44,w2,w11,w5,w24,w91,w130],[w4,w2,w212,w3,w5,w24,w130],[w44,w4,w18,w2,w11,w5,w24,w130],[w44,w4,w125,w2,w11,w5,w24],[w4,w2,w211,w5,w24,w130],[w44,w4,w2,w11,w5,w24,w189,w130],[w44,w4,w2,w150,w5,w24,w130],[w2,w99,w3,w5,w24,w91,w130],[w4,w2,w3,w5,w91,w252,w130],[w4,w21,w2,w3,w29,w5,w91,w130],[w4,w21,w2,w3,w126,w5,w24,w130],[w2,w206,w3,w5,w24,w91,w130],[w4,w2,w3,w5,w91,w157,w130],[w4,w2,w3,w5,w24,w253,w130],[w4,w18,w3,w5,w91,w122,w130],[w4,w18,w2,w11,w5,w24,w91,w130],[w4,w18,w2,w3,w29,w5,w91,w130],[w4,w18,w2,w3,w126,w5,w24,w130],[w4,w2,w3,w5,w254,w91,w130],[w4,w2,w3,w5,w255,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_10 : qh0 2 lr_T 7 lr_d_2_7_10 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 446 [9533276115384262673,3459064355232237743,3220674479253565443,14923833589316127782,12177116841583313181,5833587804109660535,18113143429712639317,5764908664667327829,4348418113672562773,4289094800358266711,80800122246035528,1239367315884093744,3129236788091343872,3675179029583156267,7402716137728770529,12320646009964968367,12683034934116356379,15058830078348939515,13167224300675772955,1996408482920661009,15780801873957818368,15110245260970885339,6200887434418109114,1383132924668083343,3135617852014330673,2355522293240804022,3103317822194955926,14604366218051718703,2162028819830059952,18136748866974519603,318523549884964,12011306570298818835,17299188186342165259,1152941343669996488,2129957098115362835,2613248876227010049,3683382748911903302,867820494812873185,1931498499387]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_11 : LLN := [[w4,w2,w3,w5,w198,w24,w91],[w4,w47,w2,w11,w5,w24,w91,w130],[w4,w47,w2,w3,w126,w5,w24,w130],[w4,w2,w3,w5,w24,w91,w149],[w4,w93,w3,w5,w91,w122,w130],[w4,w2,w11,w5,w91,w122,w130],[w4,w2,w3,w136,w5,w91,w130],[w93,w2,w3,w53,w5,w24,w91,w130],[w4,w93,w3,w5,w24,w237,w130],[w4,w93,w2,w11,w5,w24,w91,w130],[w4,w93,w2,w256,w3,w5,w24,w130],[w4,w93,w2,w3,w29,w5,w91,w130],[w4,w93,w2,w3,w126,w5,w24,w130],[w4,w93,w2,w3,w5,w24,w164,w130],[w4,w2,w3,w5,w24,w91,w199],[w2,w196,w3,w5,w24,w91,w130],[w4,w2,w3,w5,w91,w161,w130],[w4,w125,w2,w11,w5,w24,w91,w130],[w4,w125,w2,w3,w126,w5,w24,w130],[w4,w125,w2,w196,w3,w5,w24,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_11 : qh0 2 lr_T 7 lr_d_2_7_11 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 381 [13484373288422596625,795935557003649119,12655133850785333688,17299188190656060156,16145944458604060465,2404846480744387377,3110592112642231118,14393806980963716123,13461867589863657479,17658951817856426160,816664113690509345,6247553969767010485,13484340307821715473,15780633781869897295,13599664348201681171,35039310424055324,1369113127165865258,18017560824926677505,12807309357529174315,12970702278161062586,17299188190445581820,3166643013828484913,2157990170611351569,2449991265079529779,12734968953284353979,869125390210282160,12365788526877217584,14540614981613007327,1220778078927657897,3122670003085639951,7473176074694801334,18014700875199224619,15955102244113419206,13731277467743748097,7201558221654331841,80325778]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_12 : LLN := [[w125,w2,w196,w3,w5,w24,w91],[w4,w125,w2,w3,w5,w200,w24,w91],[w4,w125,w2,w3,w5,w91,w161],[w4,w125,w2,w3,w5,w24,w91,w201],[w4,w125,w2,w11,w3,w5,w24,w91],[w4,w125,w2,w11,w5,w24,w91],[w4,w125,w2,w256,w3,w5,w24,w91],[w4,w125,w2,w3,w29,w5,w91],[w4,w125,w2,w3,w5,w24,w91,w23],[w4,w125,w2,w3,w126,w5,w24,w91],[w4,w125,w2,w3,w126,w5,w24],[w4,w125,w2,w3,w5,w24,w91,w164],[w2,w3,w105,w5,w24,w91,w130],[w4,w2,w11,w3,w29,w5,w91,w130],[w4,w2,w11,w3,w126,w5,w24,w130],[w4,w2,w11,w3,w126,w24,w130],[w4,w2,w105,w5,w24,w91,w130],[w2,w11,w105,w5,w24,w91,w130],[w2,w105,w5,w24,w91,w130],[w4,w2,w11,w218,w5,w24,w91,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_12 : qh0 2 lr_T 7 lr_d_2_7_12 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 438 [2167128674057384416,13815666117351021724,116241442151054019,14649068865747075840,1239402497005203935,1008594985283547407,13959408088285532084,5201968922304953,2162181880704602416,18166952578090004755,17938366400993236927,4746779842416074573,6129235660568356592,12392146457697834347,13912464773921128927,11245825893668557039,8033060812059983804,1238490033770408391,142757015195907571,18211078223340581120,17371282149131514909,15139778253247263236,8882257323578096561,2879701299098668018,13668953133369803231,7778792471548269373,9969747311690541160,10672962155109959851,9471315516710780929,12737218544193830913,17915321384599359667,13240444343053947933,11581581742497312947,2167143730606315551,12953413949143596032,5425619168046443348,339661836929524920,9844870852181220126,9969747311849496381,12141927294845274283,2167143730607047135,14624801727619129088,2160724358065008475,4746613324656008964,16094471211127741951,17705253574786384209,6581199365654656285,16094586464875467231,13294644997855230033,2160128990995668873,181]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_13 : LLN := [[w4,w2,w11,w29,w5,w91,w130],[w4,w2,w11,w126,w5,w24,w130],[w4,w2,w11,w126,w24,w91,w130],[w4,w2,w11,w126,w24,w130],[w4,w2,w11,w178,w5,w24,w91,w130],[w4,w2,w11,w5,w182,w24,w91,w130],[w4,w2,w11,w5,w24,w179,w91,w130],[w4,w2,w60,w3,w126,w5,w24,w130],[w4,w2,w256,w3,w29,w5,w91,w130],[w4,w2,w256,w3,w126,w5,w24,w130],[w4,w2,w257,w3,w126,w5,w24,w130],[w4,w2,w150,w5,w24,w91,w130],[w4,w2,w3,w126,w24,w23,w130],[w4,w2,w3,w29,w5,w91,w130],[w4,w2,w3,w126,w24,w164,w130],[w4,w2,w3,w126,w5,w24,w179,w130],[w4,w180,w2,w3,w126,w5,w24,w130],[w4,w2,w258,w3,w126,w5,w24,w130],[w4,w2,w3,w181,w126,w5,w24,w130],[w4,w2,w3,w126,w178,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_13 : qh0 2 lr_T 7 lr_d_2_7_13 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 358 [13028914903922106385,8001630949795291012,1233424550730448728,11904454142271164723,14537351148633565199,16071952392924185520,11530306989981744209,12733944487468726859,16072127349503175664,1080896972691451217,14131726366590635944,9293882594426180063,12613427098314465194,17662541877383590078,794355344051777722,75395645596360459,17786604241096348416,16069143843322053917,16069143843321935697,1373615593778706513,72519048288829936,2234120770538438961,3530823940479561928,16227346872435219201,4806107572257214465,913030000736788267,15188449245560615096,13019910035493224726,77746595826420722,7225106410683699486,16221404110623810260,2157628312166778561,1373599287009786484,1206063932705464065,15573260723052285953,85850975547289778,85867467074068959,17299171693451895263,120730666269]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_14 : LLN := [[w4,w2,w3,w126,w5,w182,w24,w130],[w4,w2,w174,w5,w24,w91,w130],[w4,w2,w11,w5,w24,w259,w130],[w4,w2,w260,w5,w24,w130],[w4,w2,w213,w3,w5,w24,w130],[w4,w2,w99,w3,w29,w5,w24,w130],[w4,w2,w99,w3,w5,w24,w23,w130],[w4,w2,w3,w261,w5,w24,w130],[w4,w2,w262,w206,w3,w5,w24,w130],[w4,w2,w206,w11,w5,w24,w130],[w4,w2,w206,w3,w29,w5,w24,w130],[w4,w2,w11,w5,w24,w157,w130],[w4,w2,w60,w3,w5,w157,w130],[w4,w2,w3,w29,w5,w157,w130],[w4,w2,w3,w136,w5,w24,w130],[w4,w18,w11,w3,w5,w24,w122,w130],[w4,w18,w11,w5,w24,w122,w130],[w4,w18,w2,w105,w5,w24,w130],[w4,w18,w2,w3,w109,w5,w24,w130],[w18,w2,w3,w109,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_14 : qh0 2 lr_T 7 lr_d_2_7_14 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 453 [795815241913143297,9563956887845724177,16081003098161723743,16080959038489802817,1383132926030152801,6248088440623792158,7740437683196398747,6147414673313501580,13075484384098276296,8680820478796589910,3459661720104384632,7041852614390055187,12876982360407314677,11534581603439473089,221535856701491887,2162027763255598916,2237065129244037603,10667685984090407358,10381656619899100187,990141011881037306,5428541754007687984,5245990744777734861,18014733919317444282,3536224970844349640,6299309972721102851,13166285654650290075,8497030422927558,13040843281544077791,1418773636695723803,813445098612268545,1448763834001988363,2460689435371707905,2025375233403384356,16145721856366739755,13122908805434250033,78489422328498955,13021313971496147742,7747913154431790964,17107886039427995755,1296116388585340929,3536416571568028187,17630307946802970899,13598838678165077430,17806971228629486475,17]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_15 : LLN := [[w4,w2,w3,w263,w5,w24,w130],[w4,w18,w2,w3,w5,w138,w24,w130],[w4,w18,w3,w5,w264,w24,w130],[w4,w2,w3,w5,w265,w24,w130],[w4,w2,w143,w266,w5,w24,w130],[w4,w2,w188,w143,w3,w5,w24,w130],[w4,w2,w188,w3,w5,w24,w130],[w4,w2,w143,w11,w5,w24,w130],[w4,w2,w143,w3,w5,w24,w23,w130],[w2,w267,w143,w3,w5,w24,w130],[w2,w143,w266,w5,w24,w130],[w2,w188,w143,w3,w5,w24,w130],[w2,w143,w3,w5,w268,w24,w130],[w2,w143,w11,w3,w5,w24,w130],[w2,w143,w11,w5,w24,w130],[w2,w143,w3,w5,w24,w23,w130],[w4,w47,w11,w5,w24,w122,w130],[w4,w47,w2,w3,w105,w5,w24,w130],[w4,w47,w2,w11,w105,w5,w24,w130],[w4,w47,w2,w105,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_15 : qh0 2 lr_T 7 lr_d_2_7_15 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 530 [12012489993511755793,5724624587174507547,1369095506954007595,1234182127855909377,2089916311780143584,16145719264909860865,16303668651295118129,1232890516498265249,1945573953723109632,13482452489945697211,1493156284109994427,11868292011567284496,5044050493397073937,7039724025392351503,13958418534191122703,3674955987930193393,7052536662863839249,13066835563322689789,12342332610817863881,11692473912716790891,1239334451575161412,4950575297540004608,16999699912893497115,13482445479866274099,12989705900651166532,1967596269472100794,77458403223422027,4919261824811999664,2284444636438183551,7796575452939034098,13407111577400775020,11835585026184658852,4841278563944987,4920933128694313499,4785378236341019,7753909498707710259,18061327550067094683,11199225971555112733,7760815531244330484,3536222913538143387,12573844323876777987,12989567827152161599,14393806980963742705,1853710927700901895,11494460282399207425,5218440600377889089,4842093969153560,14625844230278788277,16093251221648337771,1186378865]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_16 : LLN := [[w4,w2,w169,w5,w24,w130],[w4,w47,w2,w11,w5,w24,w189,w130],[w4,w47,w2,w150,w5,w24,w130],[w4,w125,w2,w11,w5,w24,w122],[w4,w2,w3,w105,w5,w24,w122,w130],[w4,w2,w11,w3,w136,w5,w24,w130],[w4,w2,w11,w105,w5,w24,w122,w130],[w4,w2,w105,w5,w24,w122,w130],[w4,w2,w11,w136,w5,w24,w130],[w4,w2,w11,w5,w24,w149,w122],[w4,w2,w11,w5,w24,w149],[w4,w2,w150,w5,w24,w122,w130],[w4,w2,w3,w136,w24,w23,w130],[w4,w2,w3,w5,w24,w149,w23],[w4,w2,w3,w5,w269,w24,w130],[w4,w2,w270,w3,w136,w5,w24,w130],[w4,w2,w214,w3,w5,w24,w130],[w4,w2,w196,w11,w5,w24,w130],[w4,w2,w196,w3,w5,w24,w23,w130],[w4,w2,w11,w5,w24,w161,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_16 : qh0 2 lr_T 7 lr_d_2_7_16 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 479 [8770390843014111249,9765945204513474424,8667242932701936052,221520882290948168,1239367315884241375,5004026088804099072,5548703354303563652,16515250762767270164,6421941589150226098,14146879634276200449,3674938585069510480,15780634744225406721,8583285897750392595,5842081026540638917,16093044776694187055,9736207712481401697,8205395066250272245,16068862291841388890,905774754279610737,2162027681908634683,6463198878555443507,16145804169621718427,8205325791018423089,6248018372864576346,11199093467384296811,16145857025571228493,2173832146856252209,15567678120549174539,3683382742772531892,1453415774046663441,12838411238131310081,13487202452233109426,12912347971543857931,2571777686682803645,86412822616681286,77458408843845151,14275077239921228128,16076754642439686852,3462159534875810673,6248381252067393811,13046726596834626715,3513071702614062777,79143860456669233,8205278059353420574,908415092567003324,13166755894395465976,2249]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_17 : LLN := [[w4,w125,w2,w105,w5,w24,w130],[w4,w125,w2,w214,w3,w5,w24],[w4,w125,w2,w196,w11,w5,w24],[w4,w125,w2,w196,w3,w5,w24,w23],[w4,w125,w2,w215,w5,w24],[w4,w125,w2,w11,w5,w24,w161],[w4,w125,w2,w3,w105,w5,w24],[w4,w125,w2,w3,w5,w24,w189],[w4,w125,w2,w11,w3,w29,w5,w24],[w4,w125,w2,w11,w105,w5,w24],[w4,w125,w2,w105,w5,w24],[w4,w125,w2,w11,w5,w24,w189],[w4,w125,w2,w11,w29,w5,w24],[w4,w125,w2,w3,w109,w5,w24],[w125,w2,w3,w109,w5,w24],[w4,w125,w2,w3,w5,w138,w24],[w4,w125,w2,w150,w5,w24],[w4,w2,w11,w173,w5,w24,w130],[w4,w175,w2,w105,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_17 : qh0 2 lr_T 7 lr_d_2_7_17 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 554 [5764910153907429393,7748088934801182539,13166791061812410040,3683382772904212159,12952260910525788928,17851066902246042657,1089309390141380381,17777595664566370556,18094714233627342621,17294193056735457759,1355507401304912064,5506578992124345857,17365807322674232093,13026309763837113535,13393622582536093622,3692389980330504671,17679990302282869521,12814266424665807696,4448909781867688191,13814429838711935251,13970095340810321841,3445167814514495422,12912122720171457403,12834128619047222063,14968753361047904191,18157523119485493183,1386472840556051485,13814439127937710929,13393619347010142134,3736821237748315359,18103051401736090897,13814422703981141493,6248017809372528566,18097748086760650091,1239402497004765663,13816963116467354419,16145962795041422166,2158693297643794707,6247917012630540104,1432164322321866013,18211150560935088945,13819218009702317052,2156376416376173761,1432188385841242108,14389783368456803121,1133500812399982514,16127332815254043568,16098149852507519921,4467883880850372481,17735115940867203379,16078330888793141191,1236152443108185217,1081130828845757408,5619327437251785168,15186929307587042239,16118399563324051377,2162044196208369593,11584397640587096849,9494859382072286708,15842289104261498948,4746640851751407923,9613896130634365053,15559531]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_18 : LLN := [[w4,w2,w173,w105,w5,w24,w130],[w4,w2,w177,w105,w5,w24,w130],[w4,w2,w105,w29,w5,w24,w130],[w4,w2,w105,w178,w5,w24,w130],[w4,w2,w105,w5,w182,w24,w130],[w4,w2,w11,w271,w5,w24,w130],[w4,w2,w11,w183,w5,w24],[w4,w2,w11,w5,w138,w24,w130],[w4,w2,w11,w5,w264,w24,w130],[w4,w2,w11,w5,w24,w204,w130],[w4,w232,w2,w3,w109,w5,w24,w130],[w4,w2,w3,w226,w109,w5,w24,w130],[w4,w2,w3,w226,w5,w24,w130],[w4,w2,w3,w109,w5,w24,w23,w130],[w232,w2,w3,w109,w5,w24,w130],[w2,w3,w226,w109,w5,w24,w130],[w2,w3,w109,w5,w227,w24,w130],[w2,w3,w109,w5,w24,w23,w130],[w4,w205,w2,w3,w5,w138,w24,w130],[w4,w2,w156,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_18 : qh0 2 lr_T 7 lr_d_2_7_18 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 566 [4842093970259985,2158551386405336245,8251121555737796596,15789058548216747704,5899562357617669083,2159115891392296113,1286862911884029368,14419951738389795123,2674563910250493967,7747395905071740267,3675179029579790557,13021685392765943825,8677710318274000726,135446483162894813,16129675010858387696,7748078582392862545,1239353143021977048,1104875603293259520,16145840381115189312,6366319076696986419,7734749663734682079,78946819164895349,16106196972861469470,9358293881986284673,7758374123906760900,79146502821253516,6075554961877048912,2167130684128868021,6556539428042152704,2159489882638628532,3530841402657949944,12324414816137568001,17631613504892025597,1233424560396412099,9965409646602621235,12948066090275158047,1279504190036767668,15279667888302141696,13835360631733096847,13183315320958072560,12686547485439459133,2165312713822641660,16121680433029263841,14120116017102374529,585338812549122079,7998412095579427102,13452465291147475899,3679755392319666341,9568948314854929169,8882381042446551108,15279299838881038616,4842093969150370,13357477670129716011,3182733347901699250,8680820478817370591,114477176]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_19 : LLN := [[w4,w2,w3,w5,w24,w204,w23,w130],[w4,w2,w3,w231,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_19 : qh0 2 lr_T 7 lr_d_2_7_19 := jc0 (nl_not := 20) (nl_bin := 244) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 40 [12412706466200367105,5404338463872778520,2158274026443353158,471557368]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def lr_d_2_7 : LLN := ((((lr_d_2_7_0 ++ lr_d_2_7_1) ++ (lr_d_2_7_2 ++ (lr_d_2_7_3 ++ lr_d_2_7_4))) ++ ((lr_d_2_7_5 ++ lr_d_2_7_6) ++ (lr_d_2_7_7 ++ (lr_d_2_7_8 ++ lr_d_2_7_9)))) ++ (((lr_d_2_7_10 ++ lr_d_2_7_11) ++ (lr_d_2_7_12 ++ (lr_d_2_7_13 ++ lr_d_2_7_14))) ++ ((lr_d_2_7_15 ++ lr_d_2_7_16) ++ (lr_d_2_7_17 ++ (lr_d_2_7_18 ++ lr_d_2_7_19)))))
set_option maxRecDepth 16384 in
theorem lr_l_2_7 : qh0 2 lr_T 7 lr_d_2_7 := (zh0 (zh0 (zh0 (zh0 lr_l_2_7_0 lr_l_2_7_1) (zh0 lr_l_2_7_2 (zh0 lr_l_2_7_3 lr_l_2_7_4))) (zh0 (zh0 lr_l_2_7_5 lr_l_2_7_6) (zh0 lr_l_2_7_7 (zh0 lr_l_2_7_8 lr_l_2_7_9)))) (zh0 (zh0 (zh0 lr_l_2_7_10 lr_l_2_7_11) (zh0 lr_l_2_7_12 (zh0 lr_l_2_7_13 lr_l_2_7_14))) (zh0 (zh0 lr_l_2_7_15 lr_l_2_7_16) (zh0 lr_l_2_7_17 (zh0 lr_l_2_7_18 lr_l_2_7_19)))))
def lr_x_2_7 := p9 lr_d_2_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_2_7 : 376 = lr_d_2_7.length := by decide +kernel
def lr_d_2_8_0 : LLN := [[w4,w2,w3,w5,w24,w184,w130],[w4,w2,w3,w5,w184,w130],[w9,w4,w2,w11,w5,w24,w130],[w9,w4,w2,w3,w29,w5,w24,w130],[w9,w4,w2,w3,w5,w24,w23,w130],[w4,w2,w73,w53,w5,w24,w130],[w4,w2,w73,w3,w5,w52,w24,w130],[w4,w2,w73,w3,w5,w24,w91,w130],[w2,w73,w3,w5,w24,w91,w130],[w4,w18,w73,w3,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_0 : qh0 2 lr_T 8 lr_d_2_8_0 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 537 [10044716148067524625,10532109910833011942,12902598575983415947,831920951859077074,8267517151019187727,1279789309611315385,16612483800960802305,2247562895331332758,3387543347436519387,1383132980447906718,14106718752787419137,4349104228936172915,14212300880040287548,6248018078173838419,13167170467526974315,13166755914648072697,14988282136339947033,15073278767418065618,15875043417545430130,10516497960712461250,16122072142616228063,3536224971062951536,12877060958168723459,7866513301867770098,18036672084086344491,3135335181764781837,14988281589283057887,5647515114891292880,2463225256549442607,4765602194015985486,13636701674376499682,5446184333066588667,14064742533120988361,15189913934321751750,15142016522431637692,3432009148984862908,14824930532421979434,1382605982445671625,16620045123646259230,18066790838266965921,2173191475464249923,17653191049823010716,1382605982445914573,3153175033908232222,3148803162782014642,13413069599271799723,7204119742893478648,14680815231567641787,15905519263107989451,1382605982445673114,15141936541652623361,11004980625047236396,3222087210598635915,15082279139522875967,14815959560085372092,2233]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_1 : LLN := [[w4,w125,w2,w73,w3,w5,w24],[w4,w2,w134,w73,w3,w5,w24,w130],[w4,w2,w134,w3,w5,w24,w130],[w4,w2,w187,w3,w5,w24,w130],[w4,w2,w3,w5,w24,w237,w130],[w4,w2,w186,w73,w3,w5,w24],[w4,w2,w186,w3,w5,w24],[w4,w2,w73,w11,w3,w5,w24,w130],[w4,w2,w73,w11,w5,w24,w130],[w4,w2,w73,w3,w5,w24,w23,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_1 : qh0 2 lr_T 8 lr_d_2_8_1 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 541 [2383301407870672913,2460312627318475694,2462729171442524811,13527893556056761035,3673687392897980,2507135164736344371,13599641789226596159,15144675233055951307,14355297714971899,2933056540220854579,4896032905866901263,2958691889739279407,8011164578265311503,6847147962199503053,15370666719955226865,18220644733375544508,4785150802775440,10036470111755309363,13629022719964030020,14662352881131480132,14142556566250528322,5465032795242254145,18280554195452180,14679289075729693666,3151600150993710011,2471557333296277234,58777555445754041,2932937146775966512,2462383543257119010,12925227768427455730,3692389967411788747,3398300158183744017,10561665232380247850,14975699305838983468,940407971647373266,6514935973201261024,1082259857242563871,5820092876273224864,14035954929516886843,5571510967925603272,940407971580065055,18039647441100288768,5834894233241965956,4583355680055473563,15516395180081072728,17992830057562072308,15352660718794954053,77985728301743316,12683034934084948176,15587204383714360498,13316374288371797404,9437008094022491980,18220101111958326450,5264502537189]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_2 : LLN := [[w4,w2,w3,w5,w24,w192,w130],[w1,w4,w18,w2,w3,w5,w24,w130],[w1,w4,w47,w2,w3,w5,w24,w130],[w1,w4,w125,w2,w3,w5,w24],[w1,w4,w2,w3,w29,w5,w24,w130],[w1,w4,w2,w3,w5,w24,w23,w130],[w4,w2,w53,w5,w52,w24,w130],[w4,w2,w53,w5,w24,w91,w130],[w2,w53,w5,w24,w91,w130],[w4,w18,w2,w53,w5,w24,w130],[w4,w2,w53,w5,w244,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_2 : qh0 2 lr_T 8 lr_d_2_8_2 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 534 [12890991112565678097,11815961845594537578,2909092411384734274,17630373437483191467,3202828790783486759,135420853881455756,9286182901312992062,17470069944885640177,2494739166767076003,10136524431240925682,1239367324473094882,4751898189133923840,4259916511393337924,16220261770068259899,5630275935739788801,2175172522720502492,15267814804734934173,1184244390950846937,14037721220453097502,3262625988712686699,3255368384572499956,5155577446309068580,3098532692595966433,15183753546810296267,8576808725501142134,12682445284810404039,5647515130058194622,1653429584721765759,9820652557872109042,9765923331865280375,1161690104613795911,7349907659874545665,13601968565059470070,2492072938308041402,16911526412530742943,17632922397428069300,11095959965204433785,2167144834413808841,13399521655960349440,14807773987642799215,14977270791954823868,18213908167083912437,1386755406454443132,8224402091730673665,12763080093347034866,13745471063779262899,10561433153907925537,17415736224867354871,4945298819739409,16285035409941195755,9431227987018244706,11220502011938548663,10158183575159670715,5021378]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_3 : LLN := [[w4,w47,w2,w53,w5,w24,w130],[w4,w2,w53,w5,w24,w122,w130],[w4,w125,w2,w53,w5,w24,w130],[w4,w125,w2,w53,w5,w24],[w4,w2,w140,w5,w24,w130],[w4,w2,w53,w29,w5,w24,w130],[w4,w2,w53,w5,w24,w23,w130],[w4,w2,w53,w178,w5,w24,w130],[w4,w2,w53,w5,w182,w24,w130],[w4,w2,w247,w3,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_3 : qh0 2 lr_T 8 lr_d_2_8_3 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 562 [4611988653612204513,4715024897846447942,5135303914171961924,2962034031619009604,1461729577138249545,1013064807722430465,2748444517024931360,1090473797611365422,5276888419241572598,5518119634029454004,16941980079837608226,2487950043472016363,17018764889490101746,13229635324832717804,2428032980651834177,14972146337160433388,14550170486929541598,13741010305678086382,2773973440193958718,17958941327468525695,18179617528631958888,16357093126576274589,8644444890786169105,4345113612877690684,2159204405732047007,12648910062127124400,13616542178178674549,2215401585467431159,10324022495878910769,11477845057291915082,4932971162511931325,17601109976149364603,8625647744864407418,3679779458891387204,13100772614917008128,8265379956405270628,8378813896426189449,8391410325715384196,13740483694833397064,10816399115178684430,17075954887591381167,11032448791088995086,8338635831847602459,4737451219779898319,4854259946213243,12434913568266382315,4920656820898775663,10683176346857041132,4916556719490779628,1238186726326070508,16573265539465284864,886693108319153339,13339138875513054130,13527894075865242664,5529378820588354493]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_4 : LLN := [[w4,w2,w3,w5,w24,w168,w130],[w78,w2,w3,w5,w24,w91,w130],[w78,w4,w18,w2,w3,w5,w24,w130],[w78,w4,w47,w2,w3,w5,w24,w130],[w78,w4,w125,w2,w3,w5,w24,w130],[w78,w4,w125,w2,w3,w5,w24],[w78,w4,w2,w11,w5,w24,w130],[w78,w4,w2,w3,w29,w5,w24,w130],[w78,w4,w2,w3,w178,w5,w24,w130],[w78,w4,w2,w3,w5,w182,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_4 : qh0 2 lr_T 8 lr_d_2_8_4 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 492 [15989467656196579345,3011485578340052771,15041933957751888626,13822624445753447091,13795284042673490928,10678561568106344626,8465354234862635,1098432709281631078,17454811062588960547,838546885389369336,13822408359509406479,823023121168292848,135437718257842111,17946604984746455870,15199964451109479112,3593750398463294194,13335013635030196783,2162820032095574722,2159774153358446899,2791437437388317188,4605199033547094287,2871827137983647996,77462656266125086,11384007131788370528,13988850877375634162,3147025237630187773,18072323873785429794,2454799613306169357,16929632011178355666,12465308785817011938,13834281955796954332,135632232527158731,6903828859357049630,18083012180692373052,17815180563314885573,3593657373035361309,17698008937715940442,6664271351472963499,9048890499539681759,3242610642734940641,17344160712237067708,15875042502717395995,3274919855501552994,8953098826910383883,9055758214947369183,12682439139176354487,7040998654924737489,14610155201640537260,17846777603942957505,6663861549371534443,3593905590445222828,4948520014480154131,2158548162271954502,12422669040816495411,10444600134338731948,14030872807458594732,10]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_5 : LLN := [[w4,w2,w3,w5,w52,w24,w91,w130],[w4,w21,w2,w3,w5,w52,w24,w130],[w4,w47,w2,w3,w5,w52,w24,w130],[w4,w2,w3,w5,w52,w24,w122,w130],[w4,w125,w2,w3,w5,w52,w24,w130],[w4,w125,w2,w3,w5,w52,w24],[w4,w2,w147,w5,w24,w130],[w4,w2,w60,w3,w5,w52,w24,w130],[w4,w2,w257,w3,w5,w52,w24,w130],[w4,w2,w3,w5,w250,w24,w130],[w4,w2,w3,w5,w52,w182,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_5 : qh0 2 lr_T 8 lr_d_2_8_5 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 542 [8469292235481105,11597379071433504874,12386057837620764146,17629609150928063370,3134876836701078813,4467870033359194567,8586013733827669043,142439152447222200,4877617713057504130,14322346078615683511,17460983112780480790,9520460770073244182,142443347392610804,17590955665387102747,12979167646031552281,1641213733203165681,12829389874323459873,17345384214680447152,2356143607597253917,17483242898150740447,14065832425470156704,3297362779773671110,8668476838137072253,2151596861435197967,13816427629881601244,1088777076724321735,1255497363468916698,2479231260438109682,13677355170493493980,9592097727407955407,3030679135218051599,5899676058218388731,18148657284987735993,1383132927906008028,4357223004895428609,14342976613746865095,16081304364371795829,14342962914266700113,76562395497454709,16116799774292099888,16102762163641940817,8079360455984314961,1264521335547825271,2260808210275578848,9773082888653745264,8606413697684641563,16145717043343670028,15295557135918568241,5899508894366196850,4910124766335588272,16445771749275782011,1459663552590070884,17294351899867422209,11600078271545322534,14280681747028877554,3423938786637089346,8737939624490102]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_6 : LLN := [[w4,w2,w209,w3,w5,w24,w130],[w44,w2,w3,w5,w24,w91,w130],[w44,w4,w18,w2,w3,w5,w24,w130],[w44,w4,w125,w2,w3,w5,w24],[w44,w4,w2,w11,w5,w24,w130],[w44,w4,w2,w3,w5,w24,w23,w130],[w4,w21,w2,w3,w5,w24,w91,w130],[w4,w18,w2,w3,w5,w24,w91,w130],[w4,w2,w3,w5,w244,w24,w91,w130],[w4,w47,w2,w3,w5,w24,w91,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_6 : qh0 2 lr_T 8 lr_d_2_8_6 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 481 [4841149916053521,3193578957138869478,874495602418917956,2171933687008928692,4968910710820841657,1246446839246638036,7407126162831520224,2612874227525270198,16430853225067295435,1348744803473600696,17465627862629605406,5899471563649947661,15158115984211046956,3117801620074783335,2170100800481714043,17501759056196613088,15862286878559622429,8907129823730383074,13123267341654942331,3683383614528774647,4345782185060728849,14155873301512976142,16412590646849557443,17701413676013460976,17605522982769608155,1005630987063744029,16280781724290322376,5527042862022336001,4807102994959583044,16081022520475300555,3738006569164359265,13214088778718649875,13492989277053708987,17490777682057748267,12308930601892498032,13233297512000863147,6918058112817633473,6051922210918890202,12444227470831514479,12473781424861402283,12883845077439527641,4542761750702787360,1294538559817702098,1716354242919297503,2306372339978411521,2355912992281459634,1007325827868265246,2158397228803931112,11249467891198403111,2162257015278432735,5459822119741415731,4662540265671528260,6277451342996521676,851659851516736580]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_7 : LLN := [[w4,w2,w3,w5,w24,w91,w122,w130],[w4,w2,w3,w5,w91,w122,w130],[w4,w93,w2,w3,w5,w24,w91,w130],[w4,w2,w3,w5,w24,w91,w237,w130],[w4,w125,w2,w3,w5,w24,w91,w130],[w4,w125,w2,w3,w5,w24,w91],[w4,w2,w11,w3,w5,w24,w91,w130],[w4,w2,w11,w5,w24,w91,w130],[w4,w2,w60,w3,w5,w24,w91,w130],[w4,w2,w256,w3,w5,w24,w91,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_7 : qh0 2 lr_T 8 lr_d_2_8_7 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 534 [54590881490133009,803371520175502370,15056607442835255874,12875987806769006383,2650687402928753440,3683382768352485276,8057207885365637649,2463013657934962212,17974393041404326367,851448413597679056,2747401186605658667,2162256832842280230,13426069254965420339,18122404764864943100,841517459229684283,8205324517456112340,2160279611615685416,8205549785079472087,1932520886469402111,2305894831772343809,17488076252492987314,795918513220011805,9358370232534698795,6918058112817634498,18430594220228999626,14608222479243513799,13957923940637360313,18213156894601333913,16113031317999671325,11285118881868138113,3738006503157987611,2918859740504268307,17498736113777126578,14972723501805461323,14592190132180753913,12874994033491042201,2160744716589257260,13969745893168774360,17334882697473736655,15868747689683261725,9973784453936570385,4337231331986805215,14419957126571729572,13603811759237415604,13453290896395840186,18043986322588150691,3683382751210797341,16114941868294275553,17567013686044653713,4325177424935035677,16072210303836872618,13650937785672054129,18267127133144305577,1007251661325474061,2157418545458121497,16103457324836970457,11664053766712242337,3674955987931736498,4832149831159906785,14126469025654624798,2158415728033573804,3459063585694005050,11749678858771635731,16725800461670797988,16077476478377963706,2465974164780193]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_8 : LLN := [[w4,w2,w257,w3,w5,w24,w91,w130],[w4,w2,w3,w29,w5,w24,w91,w130],[w4,w2,w3,w29,w5,w91,w130],[w4,w2,w3,w5,w24,w91,w23,w130],[w4,w2,w3,w126,w5,w24,w91,w130],[w4,w2,w3,w126,w5,w24,w130],[w4,w2,w3,w5,w24,w91,w164,w130],[w4,w2,w3,w178,w5,w24,w91,w130],[w4,w2,w3,w5,w182,w24,w91,w130],[w4,w2,w3,w5,w24,w179,w91,w130],[w4,w2,w3,w5,w24,w259,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_8 : qh0 2 lr_T 8 lr_d_2_8_8 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 545 [10117899642012426257,12333752731139222286,11653280144244218685,11289305163705149641,1288048305845477855,7233982475710370609,14680832134535332026,8121128999633074868,3535853549386182836,9170134494291689747,13096235767864074057,12991022211221287632,862190773254348576,6421557254167846812,4943901952972722655,76765431066988043,4953027217968935710,3110688502572037583,12723195797315277023,840900024479663056,13126700481318662324,2162040949064714114,2255164250578301713,805476630716116216,10511132184795984557,11664297874714962849,14743775424060371125,2160216951149505291,77459571438848954,3276923016687448784,4746524820527509686,7052418273556607711,2157799938822472186,7502417220654271255,14817369685165773279,17839285241558315184,4187767934101215517,6968207176265490187,16071951910283682271,12732202864087005345,488290782585684240,9358231724656970656,13441735884750377649,16080959039199714802,1282571987084769953,14591571533719876576,15345939618069936632,12369641953193284252,11248632085792989663,13256941411755013849,77055702001040576,13782224047731454750,18211362534391564903,2158362509356309021,16145717044816785163,17927035357107196721,12513928566623297404,13414567398763246236,13411139946124198602,15347355702989721823,10044716148067524625,2484624876005082854,2158012333911320955,4290818269754657835,3142522067236932731,14756461772705417143,1]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_9 : LLN := [[w272,w4,w2,w11,w5,w24,w130],[w272,w4,w2,w3,w5,w24,w23,w130],[w4,w2,w99,w3,w5,w24,w130],[w4,w2,w3,w5,w24,w252,w130],[w4,w21,w2,w3,w29,w5,w24,w130],[w4,w21,w2,w3,w5,w24,w23,w130],[w4,w2,w206,w3,w5,w24,w130],[w4,w2,w3,w5,w24,w157,w130],[w4,w18,w3,w5,w24,w122,w130],[w4,w18,w2,w11,w3,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_9 : qh0 2 lr_T 8 lr_d_2_8_9 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 585 [6036230949432066529,4347013638572459419,13065701041301641020,15928735262545034329,3195786300902258027,13679323086856219436,229986160907001302,13007160170893849264,3135928072234478434,3205890178372776630,1232890615193938987,10520427640292891392,16114620889684057890,2502702026625460065,18137437963007109417,13495913655295490897,2070417164245168375,18138734935000794399,2277167293678967581,13330711045981733146,16081018030759297723,13411604309156739169,4304240116359368523,17600285114637193915,3117779244977730656,13348873236540153611,3679790544852859282,16115081996894273553,8817890791830866273,13011447173602048836,3692389931927512563,8247975339632898833,15264823090588333191,4254907115155600502,61883813240511303,12655852873691697459,13122919959857585952,10057262076153928338,7844302177282165922,14598935091339637215,11200698206750105505,1781681201169424267,13310670393002106369,17488234584564806898,13390923470308361757,3141590151392350104,15803055354785926034,4263514929103576563,17344133686606148857,11037083586861460253,14393806988986358827,806002981404876807,10025645139602305202,16139526647324121273,10057225097131897025,10056741999156006411,4323474554593810386,13229072628866745594,4414569658522710963,16106973122847804571,2265793787692957617,31867740017]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_10 : LLN := [[w4,w18,w2,w11,w5,w24,w130],[w4,w18,w2,w60,w3,w5,w24,w130],[w4,w18,w2,w3,w29,w5,w24,w130],[w4,w125,w2,w3,w5,w244,w24],[w4,w2,w3,w5,w254,w24,w130],[w4,w2,w3,w5,w198,w24],[w4,w2,w143,w3,w5,w24,w130],[w2,w143,w3,w5,w24,w130],[w4,w47,w3,w5,w24,w122,w130],[w4,w47,w2,w11,w3,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_10 : qh0 2 lr_T 8 lr_d_2_8_10 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 518 [12954234896841433105,8210431124616977913,7052597396934237687,11199110253943305919,13679325112668643227,873128465935398774,14369710013690911595,1233424557897378677,16081433965223817984,2004932798136316609,17636623296353066820,12817030719078677458,2886234649296160700,8212067402288773052,15199964791701616071,17496485734273769489,17708680561679903517,13789815468034295581,12816976215523663344,7790647578181564349,1294538042072151996,3692389937543191388,18129728057438727276,13536970707109291209,14680540881239351762,1383132924782260155,16088624939915149342,14143504220228437953,14135875306684433445,8626438880087449157,14388213795898436,17473165185499931153,14351038835455510301,1718534232913770869,2963369736731168769,17482116310278599307,10543764848215194251,13340298252166731962,17560582514861460008,10854879800592407581,4941650265879747753,76570765194740191,5240300505187554096,16090730209748814731,3404952078229831361,4912615692976491413,1780201219715712148,16429268312953913374,16099885647812365091,12988583300660348113,1239402500256901303,6709785226722452480,12948988316810625439,13014073278997481539,318381500522580409]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_11 : LLN := [[w4,w47,w2,w11,w5,w24,w130],[w4,w47,w2,w3,w5,w24,w23,w130],[w4,w125,w2,w3,w5,w24,w122],[w4,w2,w11,w3,w5,w24,w122,w130],[w4,w2,w11,w5,w24,w122,w130],[w4,w2,w3,w5,w24,w122,w23,w130],[w4,w2,w3,w136,w5,w24,w122,w130],[w4,w2,w3,w136,w5,w24,w130],[w4,w2,w3,w5,w24,w149,w122],[w4,w2,w3,w5,w24,w149]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_11 : qh0 2 lr_T 8 lr_d_2_8_11 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 511 [12953478502096437729,13164815419078090233,13798217779253287417,14167035074732900857,11212635763503643056,11199215785965493063,5311637004898918158,13165182012169507295,3679778574512003913,4917119305392190464,5527839257995264498,16087407908194398747,4467874429162244817,14536386919575720243,17920423848162150804,2101980134802317056,16145724230943357986,2157787317288375091,6463397998748562893,876864986859680223,15424622879425218351,13059045232384893172,4439297790239111603,17371283026134969499,18361702713273819058,6445177781435628829,17993458658246456636,11190633607485262877,5820672768988664287,16275739721509960119,13046817736896395088,15948057580968746489,3680270687860285457,13352241276785666816,8283312947041347762,17487675313556152107,2893759241325661725,1246537042236513323,16285160228752601568,8282694905531773108,2500844880732942516,2162029795923381026,7421403467379446243,17343937376583355234,3023589291924301597,17484376536128878066,15933159054596931101,17725640143906333151,837493106508086815,861864154658179868,2306145589123943371,2932444287800845359,11221786861382876450,17459491190522167995,1383132925483623076,2157917956693172225,10561671968407286373,14037489269698862226,10800159445137042674,571787]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_12 : LLN := [[w4,w2,w196,w3,w5,w24,w130],[w4,w2,w3,w5,w24,w161,w130],[w4,w125,w2,w11,w5,w24,w130],[w4,w125,w2,w3,w5,w24,w23,w130],[w4,w125,w2,w196,w3,w5,w24],[w4,w125,w2,w3,w5,w200,w24],[w4,w125,w2,w3,w5,w24,w161],[w4,w125,w2,w11,w3,w5,w24],[w4,w125,w2,w11,w5,w24],[w4,w125,w2,w60,w3,w5,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_12 : qh0 2 lr_T 8 lr_d_2_8_12 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 603 [1239335151319580689,16114621117290942976,10562667126111478657,14102108310283719314,13640359591241719290,16275776080005798073,16275899431253102553,3683382734023855002,17488824255107895057,2157989141004070822,5518255052978289480,12847675152872748233,13236285883628165303,13237424779394336690,8884629527251765170,2052387543230953867,12954234896841433105,16081260922795859449,6349511493254118625,8768726998666025835,2159961690716478315,7753909498717891518,18289635624973360927,17437332711140167665,3692389977680616299,10879256198482244369,3118984925896363458,7889499194313530395,15923493514396835292,13338497154239159419,13906006370954625487,18433841481422811904,16102653394847396440,14505132089676699777,14177853631156621857,14676347508395735759,15190605129837231436,14065832429090634191,18425005394378168006,18000271652788362298,13352220484540405789,18108009808964598175,12750218156551437276,13600254863869136847,17370121199572557263,10351227720562408208,17998557097587121654,13026586969662793757,5518257044818544823,16081268784131000699,5484675833226785265,1286987828493581308,70283848529950176,18166849297574769181,10510418429414735261,18130258431064222971,18166849300177169563,12813251180305816477,2134035508332797439,4467887167340781052,9509841965497913651,14681575484722110237,12880819959121714685,12686390694810074569,17428681781036039625,77089035961441783,8916002405019095856,15776636287972143570,14662494560099885001,12882476123535423867,11342612468783157479,15120760740442542076,13238842307800325569,12]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_13 : LLN := [[w4,w125,w2,w3,w29,w5,w24],[w4,w125,w2,w3,w5,w24,w23],[w4,w2,w3,w105,w5,w24,w130],[w4,w2,w3,w5,w24,w189,w130],[w4,w2,w11,w3,w29,w5,w24,w130],[w4,w2,w11,w105,w5,w24,w130],[w4,w2,w105,w5,w24,w130],[w4,w2,w11,w218,w5,w24,w130],[w4,w2,w11,w5,w24,w189,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_13 : qh0 2 lr_T 8 lr_d_2_8_13 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 554 [17998549131795357713,2861913739093851281,14662555780498186187,15544591249544544735,13123368332306532283,8916137412119411863,17428736073210928925,2071037654475694584,16275899321486097921,15891232418431739135,15923371212602854395,13392751791810870172,14685107936504905167,18143872450317760988,14974395033059073531,3736821237748121037,4357359924229701649,14401733468133932167,16095053596202727296,14373481405188590801,8650420408185994112,10914552209933304007,2162042087258223048,8391999593943077171,5161673517991900295,17428697635793619063,14373309435344364019,9761617649577966400,3536416496513807028,16115087140447060243,5359136631529796464,12987049013359374580,12986987438658766915,77837470293499459,14572522568148572958,11033249800001450947,9761723129889545532,17428698479868695007,4289538764294618581,8613617492090025848,4448905525753727096,4746579073994588435,4371057866776198263,16100863308477882333,2160850273371551697,16104856734521613679,8215374346749702146,1239402496973275871,17691675613221704960,13076044044452608285,9803341911926217561,11202551516616947003,5834897619772834527,12893809242472046609,8121505115710978383,16106975058218219580,17428697979462662609,4289810066983854583,2121744096462712]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_14 : LLN := [[w4,w2,w11,w29,w5,w24,w130],[w4,w2,w11,w178,w5,w24,w130],[w4,w2,w11,w5,w182,w24,w130],[w4,w2,w3,w109,w5,w24,w130],[w2,w3,w109,w5,w24,w130],[w4,w2,w60,w3,w5,w24,w23,w130],[w4,w2,w257,w3,w5,w24,w23,w130],[w4,w2,w3,w29,w5,w138,w24,w130],[w4,w2,w3,w5,w138,w24,w130],[w4,w2,w3,w5,w264,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_14 : qh0 2 lr_T 8 lr_d_2_8_14 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 547 [3598377284208287761,809593513614925645,812763521975976671,13004811868504363487,1102615946120262873,8375411920442695167,14374890843759177975,1383695878194492869,12827060372808052737,2161463344699462598,11199175461632305930,13166755877445409643,8554354651020310201,15958353305774175927,16227346872512011627,3471697806194290689,3312876656963174879,11199288350456280192,11212636746417478507,12881554634303052651,15471605554477747670,3535853549805239773,16914599020109758739,12341188019258195923,16117164311610928299,14649280233671923970,12948107008073129772,11542149609334420410,3200568099726885599,5242977228920309961,13452253268894933132,5526974334655016442,13973183975651224779,13763809565134285488,14033237189094197946,1239334395472612424,84993074231771187,5528110533884509508,12989420120157154632,14374135593507015,8985762817291378475,10130595759506704155,1965667559331559624,8465350775542044,14749486740061545660,13189648321455869115,14193016855567840320,13415378994177630225,2158028579941597916,6637730437561338532,17996582205888061195,910958775233134365,13000233994995123124,4740770636199147968,77175971825848587,4819487282721727008,17802480993100897778,5464066688484143149,4957285286949887474,1341525128191524]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_15 : LLN := [[w4,w2,w3,w29,w24,w23,w130],[w4,w2,w150,w5,w24,w130],[w4,w2,w3,w5,w182,w24,w23,w130],[w4,w2,w3,w5,w245,w24,w130],[w4,w2,w3,w5,w24,w246,w130],[w4,w2,w3,w5,w24,w204,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_15 : qh0 2 lr_T 8 lr_d_2_8_15 := jc0 (nl_not := 17) (nl_bin := 376) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 318 [13558931322676830225,8485877350489306340,8885115818212117371,17883512719183577367,2159295843922283749,6661043556987297638,2158002546351611383,6661042705175903695,1383132926298584519,12412785748091089694,3444053167624111663,15295495656784741446,15842312318165828022,12433013740141084689,10385189456413748605,3213522343237097837,3187143295000125309,9036140371102371871,14526315332014045549,1239367312371323338,13677334154758914099,8898388730901411538,15671167137485470061,13238005455026617126,15543848330782099378,8893900589382481623,3593891316671952825,17074461803104181779,11116199179182709492,12220720674445237449,4920185750454832018,3543757075168627884,11656666687206514604,123691715654]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def lr_d_2_8 : LLN := ((((lr_d_2_8_0 ++ lr_d_2_8_1) ++ (lr_d_2_8_2 ++ lr_d_2_8_3)) ++ ((lr_d_2_8_4 ++ lr_d_2_8_5) ++ (lr_d_2_8_6 ++ lr_d_2_8_7))) ++ (((lr_d_2_8_8 ++ lr_d_2_8_9) ++ (lr_d_2_8_10 ++ lr_d_2_8_11)) ++ ((lr_d_2_8_12 ++ lr_d_2_8_13) ++ (lr_d_2_8_14 ++ lr_d_2_8_15))))
set_option maxRecDepth 16384 in
theorem lr_l_2_8 : qh0 2 lr_T 8 lr_d_2_8 := (zh0 (zh0 (zh0 (zh0 lr_l_2_8_0 lr_l_2_8_1) (zh0 lr_l_2_8_2 lr_l_2_8_3)) (zh0 (zh0 lr_l_2_8_4 lr_l_2_8_5) (zh0 lr_l_2_8_6 lr_l_2_8_7))) (zh0 (zh0 (zh0 lr_l_2_8_8 lr_l_2_8_9) (zh0 lr_l_2_8_10 lr_l_2_8_11)) (zh0 (zh0 lr_l_2_8_12 lr_l_2_8_13) (zh0 lr_l_2_8_14 lr_l_2_8_15))))
def lr_x_1_9 := p9 lr_d_1_9
theorem lr_n_1_9 : 2 = lr_d_1_9.length := rfl
def lr_x_2_8 := p9 lr_d_2_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_2_8 : 158 = lr_d_2_8.length := by decide +kernel
def lr_d_2_9_0 : LLN := [[w9,w4,w2,w3,w5,w24,w130],[w4,w2,w73,w3,w5,w24,w130],[w1,w4,w2,w3,w5,w24,w130],[w4,w2,w53,w5,w24,w130],[w78,w4,w2,w3,w5,w24,w130],[w4,w2,w3,w5,w52,w24,w130],[w44,w4,w2,w3,w5,w24,w130],[w4,w2,w3,w5,w24,w91,w130],[w272,w4,w2,w3,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_9_0 : qh0 2 lr_T 9 lr_d_2_9_0 := jc0 (nl_not := 2) (nl_bin := 158) (next_not := lr_d_1_9) (next_bin := lr_d_2_8) (nx_not := lr_x_1_9) (nx_bin := lr_x_2_8) (fx0 lr_P 505 [12818933463228744161,1099144280773387187,10562883462432056942,18436346202473337490,10059669110624222512,1382605982445672633,17727000598533267457,10069357634338813666,2391282934061594802,13998023473560078095,13344037954748873909,5905115436558767096,13416165367885406155,1383132980500282328,6658125170058092545,16408409797126649446,2611858188801883744,4552641197035765548,1270563519815546110,213358106232220416,4317945092195636214,4572278694436220731,17502027530757735666,2216703317247541205,5721365934354063390,7410381155825557092,17753294624334438854,5716460544275640880,18434094588205666086,6871621074745818416,14322346078402776563,7373509067548918038,8486846545743181404,10734417011171363676,6871380838252535663,14365488163361602430,14378687787536702581,1239367315883894769,12948384103324345856,13794070213431158371,17997019808883865199,4943901547633373753,79310698818684031,12894403180324008734,17320681643879692982,12323815947964999237,17762080319560216783,3959349970003266377,12360123364606082383,11505456746113057231,13401198725429176311,11517106673545408348,3683383611598633148,4268038506949246993,7545337520140437094,10023932127379070030,13965612759715359772,129323825601]) lr_cfg (fun _ => lr_l_1_9) (fun _ => lr_l_2_8) lr_n_1_9 lr_n_2_8 rfl rfl (by decide +kernel)
def lr_d_2_9_1 : LLN := [[w4,w21,w2,w3,w5,w24,w130],[w4,w18,w2,w3,w5,w24,w130],[w4,w2,w3,w5,w244,w24,w130],[w4,w47,w2,w3,w5,w24,w130],[w4,w2,w3,w5,w24,w122,w130],[w4,w125,w2,w3,w5,w24,w130],[w4,w125,w2,w3,w5,w24],[w4,w2,w11,w3,w5,w24,w130],[w4,w2,w11,w5,w24,w130],[w4,w2,w60,w3,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_9_1 : qh0 2 lr_T 9 lr_d_2_9_1 := jc0 (nl_not := 2) (nl_bin := 158) (next_not := lr_d_1_9) (next_bin := lr_d_2_8) (nx_not := lr_x_1_9) (nx_bin := lr_x_2_8) (fx0 lr_P 582 [17349712948782948369,17680904473250675161,6632690207303954224,4259438542107754697,881466074759477518,17987933169957940795,13155015693535547809,15203922758698924536,13334299362995860783,14955200454264294552,14462691382563277719,1943507248289385365,15202413947812773759,2162036480515884399,4571753955422137395,13245746152489756454,1799384362757348392,2995139338640514162,8698077455312210747,2490362012751155036,1239367315883920156,12690572801934582784,7347974584039372985,12950298693356558068,5268253564530821955,8037685881264466105,10058912108067976950,17586293981149468852,5703597138699747552,15191189522562506536,10343513941686823099,6987738655933266099,17920863108741861323,6640152183995091808,13019778693957664139,1239402496770865400,11325580650289522944,2028583325191696959,10057586699226848395,15677344731941657739,6553512483745270681,11248897353070750877,13963605128443446959,13235950735855583505,17748410127477576440,14955220208861814774,12794598575153412282,15821037365042817784,1239402496887082233,13677280388130737920,11470940040531783875,11028742693629063877,17757536853172096059,17801617660502289480,12736711573868645612,8270749612171641059,4841278564933420,6902042058676173583,14924885144362284482,17973715435979275504,17351154459509165914,18279931439297171441,4841149982314993,12613714976197882639,14447347764892328895,4294479047351902706,18126756276866158395,2021003826508645537,2246183457795017787,663370]) lr_cfg (fun _ => lr_l_1_9) (fun _ => lr_l_2_8) lr_n_1_9 lr_n_2_8 rfl rfl (by decide +kernel)
def lr_d_2_9_2 : LLN := [[w4,w2,w257,w3,w5,w24,w130],[w4,w2,w3,w29,w5,w24,w130],[w4,w2,w3,w5,w24,w23,w130],[w4,w2,w3,w178,w5,w24,w130],[w4,w2,w3,w5,w182,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_9_2 : qh0 2 lr_T 9 lr_d_2_9_2 := jc0 (nl_not := 2) (nl_bin := 158) (next_not := lr_d_1_9) (next_bin := lr_d_2_8) (nx_not := lr_x_1_9) (nx_bin := lr_x_2_8) (fx0 lr_P 296 [7605330730036748305,6859247093380341644,13312861621083175367,14461560577699406776,1006766487790947473,13961049160964389817,4841223214928353,13791383206689029151,17843056970994753010,10035265701706439847,14750516208079069131,17991664185734057209,13963912796296201432,79310370502014405,11744014539015926558,11093631925967880015,14405317376505312860,17710277288403693429,8578221891776982890,6661315586104974348,13098670860498923356,10376596129961811064,10339535927053855883,10439841394865268479,10058989644967098763,17493021918714694428,10057032518087761098,77653858205351805,17594591294852772638,3593744289948196660,13009655302332317514,13963606120312638360,13962359185334393586,3322596545803291457]) lr_cfg (fun _ => lr_l_1_9) (fun _ => lr_l_2_8) lr_n_1_9 lr_n_2_8 rfl rfl (by decide +kernel)
def lr_d_2_9 : LLN := (lr_d_2_9_0 ++ (lr_d_2_9_1 ++ lr_d_2_9_2))
theorem lr_l_2_9 : qh0 2 lr_T 9 lr_d_2_9 := (zh0 lr_l_2_9_0 (zh0 lr_l_2_9_1 lr_l_2_9_2))
def lr_x_2_9 := p9 lr_d_2_9
theorem lr_n_2_9 : 24 = lr_d_2_9.length := rfl
def lr_d_2_10 : LLN := [[w4,w2,w3,w5,w24,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_10 : qh0 2 lr_T 10 lr_d_2_10 := jc0 (nl_not := 0) (nl_bin := 24) (next_not := []) (next_bin := lr_d_2_9) (nx_not := []) (nx_bin := lr_x_2_9) (fx0 lr_P 43 [1099142196486070289,17307247589421986046,17560413580169453538,3445801474716086034,4265739748268831177,2036752037151226415,114751]) lr_cfg (fun _ => kh0 1 lr_T 10) (fun _ => lr_l_2_9) rfl lr_n_2_9 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_root : dx0 2 (W lr_T) 10 theInputs.toFinset := yc0 lr_l_2_10 (by decide +kernel)

def T_raw : Nat := 14771999557399094033
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 7]⟩, ⟨.and, [13, 3]⟩, ⟨.not, [14]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := dc0 wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact dp0 (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 9) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) lr_root h hlt

end PEqualNP.Outside.V_meta_132980__k13

theorem PEqualNP.Outside.V_meta_132980__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771999557399094033 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771999557399094033 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132980__k13.upper, PEqualNP.Outside.V_meta_132980__k13.lower⟩
