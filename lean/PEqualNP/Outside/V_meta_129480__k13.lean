import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129480__k13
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
def dk0 (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (dk0 f a) = bit (f r) a := bit_table _ _
theorem qz0 (f : Row → Row) (d : Nat) (a b : Sig) : dk0 f (bin d a b) = bin d (dk0 f a) (dk0 f b) := by
  apply q5; intro r; simp only [bit_rename, bit_bin]
theorem kz0 (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (dk0 f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem zz0 (f : Row → Row) : dk0 f zero = zero ∧ dk0 f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem vz0 {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (dk0 f T) k (S.image (dk0 f)) := by
  have inj := kz0 f onto
  obtain ⟨fz, fo⟩ := zz0 f
  have pp (v) (p : proper v) : proper (dk0 f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : dk0 f (bin d a b) ∉ (insert a (insert b U)).image (dk0 f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, qz0] at fresh ih ⊢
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
def jz0 (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def yz0 (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), yz0 i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold yz0; decide +kernel
theorem xz0 (i : Nat) (hi : i < 5) (v : Nat) : W (jz0 i v) = dk0 (sig i) (W v) := by
  apply q5; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (jz0 i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold jz0; rw [f0, f0, s1, s2, g9, g9, g9]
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
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => jz0 i v) v
theorem bz0 : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (jz0 i a) = W (jz0 i b) := bz0 l hl' h
    rw [xz0 i hi a, xz0 i hi b] at e
    apply q5; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def gz0 (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem fz0 {u T k} (l : List Nat) (hT : gz0 T l = true) (s : List Nat)
    (h : g1 u (W T) k ((s.map (permN l)).map W).toFinset) : g1 u (W T) k (s.map W).toFinset := by
  simp only [gz0, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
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
      have hs' : g1 u (W (jz0 i T)) k ((s.map (jz0 i)).map W).toFinset := by
        apply ih hl' (jz0 i T) (s.map (jz0 i))
        have e1 : (s.map (jz0 i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (jz0 i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := vz0 run (sig i) onto
      rw [← xz0 i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (jz0 i)).map W).toFinset = (s.map W).toFinset.image (dk0 (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, xz0 i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def cz0 (_ : KwD) : KwM := (0, 0, 0, 0, 0, 0, 0, 0, false)
def kwOK (_ : Nat) (_ : KwD) : Bool := false
def pz0 (_ : List Nat) (_ : KwM) : Bool := false
theorem mz0 {T k : Nat} {l : List Nat} (_ : (l.map W).Nodup) (_ : l.length = k + 1)
    (_ : ∀ x ∈ l, x < 2 ^ 64) (q : KwD) (hT : kwOK T q = true) (_ : pz0 l (cz0 q) = true) :
    g1 false (W T) k (l.map W).toFinset := Bool.noConfusion hT
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem rz0 (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
theorem dz0 (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := rz0 (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem qv0 {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem kv0 (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := dz0 b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem zv0 {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem vv0 {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [g9, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem jv0 {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← vv0 hv]
  rw [kv0, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem yv0 {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def xv0 (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (xv0 N m) (Nat.pow 2 N))
theorem bv0 (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (xv0 N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [xv0, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := bv0 N m x hx
    change x * (1 + xv0 N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (xv0 N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * xv0 N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + xv0 N m * x * 2 ^ N < 2 ^ N + xv0 N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = xv0 N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * xv0 N m + 1) * 2 ^ N := by rw [Nat.mul_comm (xv0 N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem gv0 (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (xv0 N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (xv0 N (m + 1)) = 2 ^ N * Nat.mul x (xv0 N m) + x := by
      change x * (1 + xv0 N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (xv0 N m)]
      rw [Nat.mul_comm (xv0 N m) x, Nat.mul_comm (x * xv0 N m) (2 ^ N)]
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
      exact gv0 N m x hx i' j (by omega) hj
def fv0 (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif g8 w m then blkM else 0) (Nat.mul (fv0 blkM pow2N w ms) pow2N)
theorem cv0 (N w : Nat) : ∀ P : List Nat,
    fv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, fv0, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := cv0 N w ps
    simp only [List.map_cons, fv0, List.length_cons, Nat.succ_mul, f1]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change fv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem pv0 (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (fv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, fv0, f0, f1]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (fv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (fv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show fv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          fv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (fv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show fv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        fv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact pv0 N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def mv0 (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif g8 w m then 1 else 0) (Nat.mul (mv0 w ms) 2)
theorem rv0 (w : Nat) : ∀ Q : List Nat, mv0 w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, mv0, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := rv0 w qs
    simp only [List.map_cons, mv0, List.length_cons, Nat.pow_succ, f1]
    change ((bif w.testBit q then 1 else 0) ||| (mv0 w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dv0 (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (mv0 w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, mv0, f0, f1]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (mv0 w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (mv0 w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show mv0 w (qs.map (Nat.pow 2)) * 2 = mv0 w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
      change (mv0 w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show mv0 w (qs.map (Nat.pow 2)) * 2 = mv0 w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact dv0 w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem qj0 {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    g1 uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := yv0 hlt hne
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
def kj0 (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match m6 cuts i with
    | some c => yk0 u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match m6 kwms (Nat.sub i n0) with
      | some q => pz0 (p4 rest a b z ka kb) q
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
def zj0 : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match zj0 ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def vj0 (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if kj0 u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def jj0 (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match vj0 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match vj0 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match vj0 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  vj0 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def yj0 (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else jj0 true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else jj0 true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else jj0 true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else jj0 true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else jj0 false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else jj0 false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match yj0 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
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
  let uw := fv0 blkM pow2N w PM
  let vw := Nat.mul (mv0 w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (zj0 winfo) 0 hs
def xj0 (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => xj0 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev hj0 (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (gz0 T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def bj0 (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (gz0 T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem gj0 {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : bj0 T t = true) : hj0 u R T t := by
  simp only [bj0, g6, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem fj0 {u R T t k next o rest a b ja jb i} (ht : hj0 u R T t)
    (hn : ∀ s ∈ next, g1 u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ p4 rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : kj0 u k t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map cz0)) t.perms (p9 next) rest a b (nb o a b) ja jb i = true) :
    g1 u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold kj0 at hi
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
            simp only [gz0, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← p5]
          apply fz0 l hsym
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
                exact hd.1 ⟨y, hy, bz0 l hlt5 he⟩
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
        cases hg : m6 (p9 (t.kws.map cz0)) (Nat.sub i t.cuts.length) with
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
          exact mz0 (p7 nk) hlen' sub q hqok hi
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
def cj0 (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem pj0 (u : Bool) (P Q : List Nat) : cj0 u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem mj0 {u P Q m1 m2 l1 l2} (h1 : cj0 u P Q m1 l1) (h2 : cj0 u P Q m2 l2) :
    cj0 u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [f0, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem rj0 {u P Q x} (hx : WInv u P Q x) : cj0 u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem dj0 (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (mv0 w (Q.map (Nat.pow 2))) (xv0 Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, fv0 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (fv0 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (fv0 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := fv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (mv0 w (Q.map (Nat.pow 2))) (xv0 N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := cv0 N w P
  have hvw : vw < 2 ^ (M * N) := bv0 N M (mv0 w (Q.map (Nat.pow 2))) (rv0 w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact zv0
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := pv0 N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [gv0 N M (mv0 w (Q.map (Nat.pow 2))) (rv0 w Q) i j hi hj, dv0 w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, jv0 hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, g9, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem qy0 (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    cj0 u P Q ((zj0 ws).headD 0) (ws.map Prod.fst)
  | [], _ => pj0 u P Q
  | x :: xs, hxs => by
    have ih := qy0 u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := rj0 (hxs x (List.mem_cons_self ..))
    unfold zj0
    cases hs : zj0 xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [f0, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact mj0 hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using mj0 hx ih
theorem ky0 {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    cj0 u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem zy0 {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    cj0 u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ zv0
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [g9, jv0 hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem vy0 (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem jy0 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : hj0 u R T0 t) (hn : ∀ sx ∈ next, g1 u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ p4 (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : cj0 u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : vj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map cz0)) t.perms (p9 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    g1 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold vj0 at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : kj0 u k t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map cz0)) t.perms (p9 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact fj0 ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact qj0 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem yy0 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : hj0 u R T0 t) (hn : ∀ sx ∈ next, g1 u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : cj0 u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : cj0 u t.mts t.xts kaM [a]) (hkb : cj0 u t.mts t.xts kbM [b])
    (hkz : cj0 u t.mts t.xts kz [nb o a b])
    (hchk : jj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map cz0)) t.perms (p9 next)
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
  unfold jj0 at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := p9 t.cuts
  set kwms := p9 (t.kws.map cz0)
  set nx := p9 next
  set m0 := Nat.lor kRest kz
  cases h1 : vj0 u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : vj0 u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : vj0 u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact jy0 ht hn opk nk sub rlen_eq hfit (mj0 hkR hkz) (vy0 (prefWs ++ bsWs) a b z false false) hchk
        · exact jy0 ht hn opk nk sub rlen_eq hfit (by have h := mj0 (mj0 hkR hkz) hkb; rwa [List.append_assoc] at h) (vy0 (prefWs ++ bsWs) a b z false true) h3
        · exact jy0 ht hn opk nk sub rlen_eq hfit (by have h := mj0 (mj0 hkR hkz) hka; rwa [List.append_assoc] at h) (vy0 (prefWs ++ bsWs) a b z true false) h2
        · exact jy0 ht hn opk nk sub rlen_eq hfit (by have h := mj0 (mj0 hkR hkz) (mj0 hka hkb); rwa [List.append_assoc] at h) (vy0 (prefWs ++ bsWs) a b z true true) h1
theorem xy0 {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : hj0 u R T t) (hn : ∀ sx ∈ next, g1 u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : cj0 u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : yj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map cz0)) t.perms (p9 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    g1 u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    yy0 ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (rj0 ha) (rj0 hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold yj0 at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else jj0 false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map cz0)) t.perms (p9 next)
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
          have hkz := ky0 (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [g9, g9, f0, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [g9, g9]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := r8 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := ky0 (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [g9, f0, g9, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [f0, f0]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else jj0 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map cz0)) t.perms (p9 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else jj0 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map cz0)) t.perms (p9 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else jj0 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map cz0)) t.perms (p9 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := r8 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := zy0 (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [g9, g9]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := r8 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := zy0 (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [f0, f0]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := r8 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := zy0 (u := true) (z := nb 2 a b) (@qv0 ua ub _ ha.1) (@qv0 va vb _ ha.2.1) (fun i j hi hj => by
              rw [kv0, kv0, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, g9, tb_xor, g9]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := r8 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := zy0 (u := true) (z := nb 3 a b) (@qv0 ub ua _ hb.1) (@qv0 vb va _ hb.2.1) (fun i j hi hj => by
              rw [kv0, kv0, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, g9, tb_xor, g9]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem hy0 {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → cj0 u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (zj0 ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      cj0 u P Q kRest (pW ++ bW) ∧
      yj0 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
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
      have hsuf := qy0 u P Q tl htl
      unfold goBK at hgo
      cases hst : zj0 tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), zj0 l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold zj0; cases zj0 tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : zj0 (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold zj0; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : cj0 u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := mj0 hkP hsf_cov
        cases hpk_eq : yj0 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : cj0 u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := mj0 (rj0 hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (zj0 tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem by0 {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → cj0 u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (zj0 ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        cj0 u P Q kRest (pW ++ bW) ∧
        yj0 u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        cj0 u P Q kRest (pW ++ bW) ∧
        yj0 u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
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
      cases hst : zj0 tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), zj0 l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold zj0; cases zj0 tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : zj0 (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold zj0; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (zj0 tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := hy0 tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := hy0 tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : cj0 u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := mj0 (rj0 hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (zj0 tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem gy0 {u R T E t k next s hs hs_out} (hB : f6 T R E = true) (ht : hj0 u R T t)
    (hn : ∀ sx ∈ next, g1 u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (xv0 t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (p9 t.cuts) (p9 (t.kws.map cz0)) t.perms (p9 next) s hs = some hs_out) :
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
      (xv0 t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact dj0 u t.mts t.xts (lt w hw)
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map cz0)) t.perms (p9 next)
        s [] winfo s (zj0 winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := by0 winfo s [] 0 hs hs_out hfst.symm hwinfo (pj0 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        cj0 u t.mts t.xts kRest (pW ++ bW) →
        yj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map cz0)) t.perms (p9 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        g1 u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact xy0 ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
theorem fy0 {u R T E t k next} (hB : f6 T R E = true) (ht : hj0 u R T t)
    (hn : ∀ sx ∈ next, g1 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    xj0 u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (xv0 t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (p9 t.cuts) (p9 (t.kws.map cz0)) t.perms (p9 next) Ws hs = true →
    r5 u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold xj0 at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (xv0 t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (p9 t.cuts) (p9 (t.kws.map cz0)) t.perms (p9 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact gy0 hB ht hn h1
      · exact fy0 hB ht hn ss hs' hl st hst
def cy0 (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (xv0 t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def py0 (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  f6 T R E = true ∧ hj0 u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = xv0 t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = p9 t.cuts ∧ kwms = p9 (t.kws.map cz0)
theorem my0 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : f6 T R E = true) (ht : hj0 u R T t)
    (hc : cy0 t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    py0 u R T E t n0 n1 blkM M N pow2N repM allM PM QM (p9 t.cuts) (p9 (t.kws.map cz0)) := by
  simp only [cy0, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem ry0 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : f6 T R E = true)
    (hc : ∀ c ∈ t.cuts, CutP u R T c)
    (h : (bj0 T t && cy0 t n0 n1 blkM M N pow2N repM allM PM QM) = true) :
    py0 u R T E t n0 n1 blkM M N pow2N repM allM PM QM (p9 t.cuts) (p9 (t.kws.map cz0)) := by
  rw [Bool.and_eq_true] at h
  exact my0 hB (gj0 hc h.1) h.2
theorem dy0 {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : py0 u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : r5 u T k next) (hnl : nl = next.length) (hnx : nx = p9 next)
    (h : xj0 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    r5 u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact fy0 hB ht hI Wpart hs h
def qx0 (cs : List (List Nat)) (i : Nat) : Nat :=
  match m6 cs i with | some v => v | none => 0
def kx0 : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: kx0 ws
def zx0 (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => zx0 v n (v :: acc)
def vx0 (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := qx0 pal b
      vx0 pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := qx0 pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        vx0 pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            vx0 pal prev n rest2 (zx0 prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else vx0 pal prev n rest (zx0 prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := qx0 pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            vx0 pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            vx0 pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            vx0 pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            vx0 pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def jx0 (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  vx0 pal 0 tokens (kx0 ws) []
theorem yx0 : full < 2 ^ 64 := by decide
theorem full_tb (r : Row) : full.testBit r.val = true := by
  have := r.isLt; revert r; decide +kernel
theorem xx0 (a : Nat) : W (Nat.xor a full) = neg (W a) := by
  apply q5; intro r; rw [bit_neg, bit_W, bit_W, tb_xor, full_tb r]
  cases a.testBit r.val <;> rfl
def hx0 (prev : Nat → Finset Sig → Prop) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => (S = {target} ∧ proper target) ∨
      ∃ (U : Finset Sig) (a : Sig), S = insert a U ∧ proper a ∧ neg a ∉ S ∧ prev 0 (insert (neg a) U)
  | k + 1, S => (S = {target} ∧ proper target) ∨
      (∃ (U : Finset Sig) (a : Sig), S = insert a U ∧ proper a ∧ neg a ∉ S ∧ prev (k + 1) (insert (neg a) U)) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ S = insert a (insert b U) ∧
        proper a ∧ proper b ∧ a ≠ b ∧ bin d a b ∉ S ∧ hx0 prev target k (insert (bin d a b) U))
def bx0 : Nat → Sig → Nat → Finset Sig → Prop
  | 0, target, k, S => ∃ k', k' ≤ k ∧ Live false target k' S
  | r + 1, target, k, S => hx0 (bx0 r target) target k S
def gx0 (r : Nat) (T : Sig) (k : Nat) (S : Finset Sig) : Prop := ¬bx0 r T k S
def fx0 (r T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, gx0 r (W T) k (s.map W).toFinset
theorem cx0 (r T k) : fx0 r T k [] := fun _ h => by cases h
theorem px0 {r T k D1 D2} (h1 : fx0 r T k D1) (h2 : fx0 r T k D2) : fx0 r T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma mx0 {p1 p2 : Nat → Finset Sig → Prop} {target : Sig}
    (hp : ∀ k S, p1 k S → p2 k S) : ∀ {k S}, hx0 p1 target k S → hx0 p2 target k S
  | 0, S, h => by
    rcases h with h | ⟨U, a, rfl, ha, hf, hn⟩
    · exact Or.inl h
    · exact Or.inr ⟨U, a, rfl, ha, hf, hp _ _ hn⟩
  | k + 1, S, h => by
    rcases h with h | ⟨U, a, rfl, ha, hf, hn⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, ht⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, rfl, ha, hf, hp _ _ hn⟩)
    · exact Or.inr (Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, mx0 hp ht⟩)
private lemma rx0 {prev : Nat → Finset Sig → Prop} {target : Sig}
    (hp : ∀ k S, prev k S → ∀ v ∈ S, proper v) : ∀ {k S}, hx0 prev target k S → ∀ v ∈ S, proper v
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
        · exact rx0 hp ht v (Finset.mem_insert_of_mem hv)
theorem dx0 {r target k S} (h : bx0 r target k S) : ∀ v ∈ S, proper v := by
  induction r generalizing k S with
  | zero => obtain ⟨_, _, hl⟩ := h; exact q3 hl
  | succ r ih => exact rx0 (fun _ _ hr => ih hr) h
private lemma qh0 {prev : Nat → Finset Sig → Prop} {target : Sig}
    (hs : ∀ k S, prev k S → S.card ≤ k + 1) : ∀ {k S}, hx0 prev target k S → S.card ≤ k + 1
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
    · have ih := qh0 hs ht
      have hnb : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      rw [Finset.card_insert_of_notMem hnb] at ih
      have h1 := Finset.card_insert_le a (insert b U)
      have h2 := Finset.card_insert_le b U
      omega
theorem kh0 {r target k S} (h : bx0 r target k S) : S.card ≤ k + 1 := by
  induction r generalizing k S with
  | zero => obtain ⟨k', hk, hl⟩ := h; have := q4 hl; omega
  | succ r ih => exact qh0 (fun _ _ hr => ih hr) h
private lemma zh0 {prev : Nat → Finset Sig → Prop} {target : Sig}
    (hm : ∀ k S, prev k S → prev (k + 1) S) : ∀ {k S}, hx0 prev target k S → hx0 prev target (k + 1) S
  | 0, S, h => by
    rcases h with ⟨rfl, ht⟩ | ⟨U, a, rfl, ha, hf, hn⟩
    · exact Or.inl ⟨rfl, ht⟩
    · exact Or.inr (Or.inl ⟨U, a, rfl, ha, hf, hm 0 _ hn⟩)
  | k + 1, S, h => by
    rcases h with ⟨rfl, ht⟩ | ⟨U, a, rfl, ha, hf, hn⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, ht⟩
    · exact Or.inl ⟨rfl, ht⟩
    · exact Or.inr (Or.inl ⟨U, a, rfl, ha, hf, hm (k + 1) _ hn⟩)
    · exact Or.inr (Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, zh0 hm ht⟩)
theorem vh0 {r target k S} (h : bx0 r target k S) : bx0 r target (k + 1) S := by
  induction r generalizing k S with
  | zero => obtain ⟨k', hk, hl⟩ := h; exact ⟨k', by omega, hl⟩
  | succ r ih => exact zh0 (fun _ _ hr => ih hr) h
private lemma jh0 {target k' k S} (hk : k' ≤ k) (hl : Live false target k' S) : bx0 1 target k S := by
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
theorem yh0 {r target k S} (h : bx0 r target k S) : bx0 (r + 1) target k S := by
  induction r generalizing k S with
  | zero => obtain ⟨k', hk, hl⟩ := h; exact jh0 hk hl
  | succ r ih => exact mx0 (fun _ _ hr => ih hr) h
theorem xh0 {r T k S} (h : bx0 r T k S) {p q : Row} (diff : bit p T ≠ bit q T) :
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
theorem hh0 {r T k S} (h : bx0 r T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (p q : Row) (diff : bit p T ≠ bit q T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit p v = bit q v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := xh0 h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
private lemma bh0 {r target k U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (h : bx0 r target k (insert (bin d a b) U)) :
    bx0 r target (k + 1) (insert a (insert b U)) := by
  cases r with
  | zero =>
    obtain ⟨k', hk, hl⟩ := h
    exact ⟨k' + 1, by omega, Live.binary (Or.inl hd) ha hb hab hf hl⟩
  | succ r =>
    exact Or.inr (Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, h⟩)
private lemma gh0 {r k target} {w : List Sig} {z : Sig} {S} (h : bx0 r target k S)
    (hz : k7 w z ∨ z4 false w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ S', bx0 r target (k + 1) S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨S, vh0 h, ?_⟩
      intro a ha
      rcases (List.mem_append.mp (sub a ha)).imp id List.mem_singleton.mp with ha' | rfl
      · exact ha'
      · exact hw
    · have hp := dx0 h z hm
      rcases hz with hr | ⟨d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        rcases hd with hd2 | ⟨hf, _⟩
        · let U := S.erase (bin d a b)
          have ht : bx0 r target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
          exact ⟨insert a (insert b U), bh0 hd2 pa pb hab hf' ht, fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact ha
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hb
            · exact hu v hv⟩
        · exact Bool.noConfusion hf
  · refine ⟨S, vh0 h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma fh0 {r k target} {w : List Sig} {g : Gate} {S} (h : bx0 r target k S)
    (hg : g.op = GateOp.not) (sub : ∀ a ∈ S, a ∈ w ++ [gv w g]) :
    ∃ S', bx0 (r + 1) target k S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : gv w g ∈ S
  · by_cases hw : gv w g ∈ w
    · refine ⟨S, yh0 h, ?_⟩
      intro a ha
      rcases (List.mem_append.mp (sub a ha)).imp id List.mem_singleton.mp with ha' | e
      · exact ha'
      · exact e.symm ▸ hw
    · have hp := dx0 h _ hm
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
        have hS : bx0 r target k (insert (neg a) U) := (Finset.insert_erase hm').symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm''⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm'')).resolve_right (fun h => hne (hgv ▸ List.mem_singleton.mp h))
        have hfresh : neg a ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | hu'
          · exact hw (hgv.symm ▸ eq.symm ▸ haw)
          · exact Finset.notMem_erase (neg a) S hu'
        have step : bx0 (r + 1) target k (insert a U) := by
          cases k with
          | zero => exact Or.inr ⟨U, a, rfl, ha, hfresh, hS⟩
          | succ k => exact Or.inr (Or.inl ⟨U, a, rfl, ha, hfresh, hS⟩)
        exact ⟨insert a U, step, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact haw; exact hu v hv⟩
  · refine ⟨S, yh0 h, ?_⟩
    intro a ha
    have hn : a ≠ gv w g := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
theorem ch0 {r k target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hr : gs.countP isNot ≤ r) (hk : gs.countP (fun g => !isNot g) ≤ k)
    (hp : proper target) (hout : target ∈ execute gs w) :
    ∃ S, bx0 r target k S ∧ ∀ a ∈ S, a ∈ w := by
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
        exact gh0 hS rep' hsub
    · simp only [hnot, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at hr hk
      cases r with
      | zero => omega
      | succ r =>
        have hr' : gs.countP isNot ≤ r := by omega
        obtain ⟨S, hS, hsub⟩ := ih (r := r) (k := k) (w ++ [gv w g]) lg_gs hr' hk hout
        have hgop : g.op = GateOp.not := by
          cases hgo : g.op <;> simp only [isNot, hgo] at hnot <;> first | exact False.elim (Bool.false_ne_true hnot) | rfl
        exact fh0 hS hgop hsub
def ph0 (rest : List Nat) (a z : Nat) (ka : Bool) : List Nat :=
  z :: (bif ka then a :: rest else rest)
def mh0 (rest : List Nat) (a z : Nat) (ka : Bool) : List Sig :=
  W z :: kept ka (W a) (rest.map W)
theorem rh0 (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((ph0 rest a z ka).map W).toFinset = (mh0 rest a z ka).toFinset := by
  ext v; cases ka <;> simp only [ph0, mh0, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem dh0 (rest : List Nat) (a z : Nat) (ka : Bool) :
    (ph0 rest a z ka).length = (mh0 rest a z ka).length := by
  cases ka <;> simp only [ph0, mh0, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidNotRaw {rest : List Nat} {a z x : Nat} {ka : Bool} (hx : x ∈ ph0 rest a z ka) :
    x = z ∨ (ka = true ∧ x = a) ∨ x ∈ rest := by
  cases ka <;> simp only [ph0, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr h))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr h)))
theorem qb0 {rest : List Nat} {a z : Nat} {ka : Bool} (nk : (mh0 rest a z ka).Nodup) :
    ((ph0 rest a z ka).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((ph0 rest a z ka).map W).toFinset.card = (mh0 rest a z ka).length := by
    rw [rh0, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, dh0]
abbrev kb0 := Nat × Nat × Nat × Nat × List Nat × List Nat
def zb0 (T : Nat) (MTs XTs : List Nat) (bp : kb0) : Bool :=
  MTs.all (fun p => Nat.blt p 64 && tbF T p) &&
  XTs.all (fun q => Nat.blt q 64 && !(tbF T q)) &&
  Nat.beq bp.1 (Nat.sub (Nat.pow 2 XTs.length) 1) &&
  Nat.beq bp.2.1 (Nat.pow 2 XTs.length) &&
  Nat.beq bp.2.2.1 (xv0 XTs.length MTs.length) &&
  Nat.beq bp.2.2.2.1 (Nat.sub (Nat.pow 2 (Nat.mul MTs.length XTs.length)) 1) &&
  (bp.2.2.2.2.1 == MTs.map (Nat.pow 2)) &&
  (bp.2.2.2.2.2 == XTs.map (Nat.pow 2))
def vb0 (T : Nat) (MTs XTs : List Nat) (bp : kb0) : Prop :=
  MTs.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  XTs.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true ∧
  bp.1 = Nat.sub (Nat.pow 2 XTs.length) 1 ∧
  bp.2.1 = Nat.pow 2 XTs.length ∧
  bp.2.2.1 = xv0 XTs.length MTs.length ∧
  bp.2.2.2.1 = Nat.sub (Nat.pow 2 (Nat.mul MTs.length XTs.length)) 1 ∧
  bp.2.2.2.2.1 = MTs.map (Nat.pow 2) ∧
  bp.2.2.2.2.2 = XTs.map (Nat.pow 2)
theorem jb0 {T MTs XTs bp} (h : zb0 T MTs XTs bp = true) : vb0 T MTs XTs bp := by
  simp only [zb0, g6, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hM, hX⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨hM, hX, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, h5, h6⟩
def yb0 (u : Bool) (bp : kb0) : List Nat → Nat
  | [] => 0
  | w :: ws => Nat.lor (mkWI u bp.1 bp.2.1 bp.2.2.1 bp.2.2.2.1 bp.2.2.2.2.1 bp.2.2.2.2.2 w).2.2.2 (yb0 u bp ws)
def xb0 (u : Bool) (bp : kb0) (l : List Nat) : Bool :=
  !(Nat.beq (yb0 u bp l) bp.2.2.2.1)
theorem bb0 {u : Bool} {P Q : List Nat} {bp : kb0}
    (e1 : bp.1 = Nat.sub (Nat.pow 2 Q.length) 1)
    (e2 : bp.2.1 = Nat.pow 2 Q.length)
    (e3 : bp.2.2.1 = xv0 Q.length P.length)
    (e4 : bp.2.2.2.1 = Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1)
    (e5 : bp.2.2.2.2.1 = P.map (Nat.pow 2))
    (e6 : bp.2.2.2.2.2 = Q.map (Nat.pow 2)) :
    ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) → cj0 u P Q (yb0 u bp l) l
  | [], _ => pj0 u P Q
  | w :: ws, hlt => by
    have hw : WInv u P Q (mkWI u bp.1 bp.2.1 bp.2.2.1 bp.2.2.2.1 bp.2.2.2.2.1 bp.2.2.2.2.2 w) := by
      unfold mkWI; dsimp only; rw [e1, e2, e3, e4, e5, e6]
      exact dj0 u P Q (hlt w (List.mem_cons_self ..))
    have ih := bb0 (u := u) e1 e2 e3 e4 e5 e6 ws (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
    exact mj0 (rj0 hw) ih
theorem gb0 {u : Bool} {r T k : Nat} {MTs XTs : List Nat} {bp : kb0} {l : List Nat}
    (hSep : vb0 T MTs XTs bp) (hr : u = false → r = 0) (hlt : ∀ x ∈ l, x < 2 ^ 64)
    (hk : xb0 u bp l = true) : gx0 r (W T) k (l.map W).toFinset := by
  obtain ⟨hM, hX, e1, e2, e3, e4, e5, e6⟩ := hSep
  unfold xb0 at hk
  rw [Bool.not_eq_true', e4] at hk
  have hmc := bb0 (u := u) e1 e2 e3 e4 e5 e6 l hlt
  have hall : Nat.sub (Nat.pow 2 (Nat.mul MTs.length XTs.length)) 1 = 2 ^ (MTs.length * XTs.length) - 1 := rfl
  rw [hall] at hk
  obtain ⟨idx, hidx, htb⟩ := yv0 hmc.1 hk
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
  · obtain ⟨v, hv, hne'⟩ := xh0 run (p := ⟨MTs[i], hpi.1⟩) (q := ⟨XTs[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'
    rw [bit_W, bit_W]
    have hwx := hw0 x hx
    simp only [hu, ite_true] at hwx
    exact hwx
theorem fb0 (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow, decide_eq_true rfl]
theorem cb0 {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h)]
theorem pb0 {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    cases h : Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p)
    · rfl
    · have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
      rw [g9, hwp, Bool.false_and, fb0] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    cases h : Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p)
    · rfl
    · have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
      rw [g9, hwp, Bool.false_and, fb0] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [g9, f0]
      by_cases hip : i = p
      · subst hip; rw [hwp, fb0]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, cb0 hip]; rfl
        · rw [cb0 hip, cb0 hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    cases h : Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p)
    · rfl
    · have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
      rw [g9, f0, hwq, fb0, Bool.or_true, Bool.true_and, cb0 hpq.symm] at e
      exact Bool.noConfusion e
abbrev Ch4D := Nat × Nat × Nat × Nat
abbrev Ch4M := Nat × Nat × Nat × Nat × Nat × Nat
def mb0 (T : Nat) (c : Ch4D) : Bool :=
  Nat.blt c.1 64 && Nat.blt c.2.1 64 && Nat.blt c.2.2.1 64 && Nat.blt c.2.2.2 64 &&
  tbF T c.1 && !(tbF T c.2.1) && tbF T c.2.2.1 && !(tbF T c.2.2.2)
def rb0 (c : Ch4D) : Ch4M :=
  let m0 := Nat.pow 2 c.1
  let m1 := Nat.pow 2 c.2.1
  let m2 := Nat.pow 2 c.2.2.1
  let m3 := Nat.pow 2 c.2.2.2
  (Nat.lor m0 m1, m0, Nat.lor m1 m2, m1, Nat.lor m2 m3, m2)
def db0 (l : List Nat) (m : Ch4M) : Bool :=
  l.all fun w =>
    !(Nat.beq (Nat.land w m.1) m.2.1) &&
    !(Nat.beq (Nat.land w m.2.2.1) m.2.2.2.1) &&
    !(Nat.beq (Nat.land w m.2.2.2.2.1) m.2.2.2.2.2)
private lemma qg0 {d : Nat} (hd : d < 2) {a b : Sig} {p q : Row}
    (ha : bit p a = true → bit q a = true) (hb : bit p b = true → bit q b = true) :
    bit p (bin d a b) = true → bit q (bin d a b) = true := by
  intro hp
  rw [bit_bin] at hp ⊢
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · simp only [ite_true, Bool.and_eq_true] at hp ⊢; exact ⟨ha hp.1, hb hp.2⟩
  · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hp ⊢
    exact hp.imp ha hb
theorem kg0 {T k : Nat} {l : List Nat} (c : Ch4D)
    (hc : mb0 T c = true) (hk : db0 l (rb0 c) = true) :
    gx0 1 (W T) k (l.map W).toFinset := by
  simp only [mb0, g6, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hc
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
    dsimp only [rb0] at hkw
    simp only [Bool.and_eq_true, Bool.not_eq_true', pb0 hne01, pb0 hne12, pb0 hne23] at hkw
    obtain ⟨⟨k01, k12⟩, k23⟩ := hkw
    rw [bit_W, bit_W, bit_W, bit_W]
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
    · cases hb1 : w.testBit c.2.1; rw [h0, hb1] at k01; exact Bool.noConfusion k01; rfl
    · cases hb2 : w.testBit c.2.2.1; rw [h1, hb2] at k12; exact Bool.noConfusion k12; rfl
    · cases hb3 : w.testBit c.2.2.2; rw [h2, hb3] at k23; exact Bool.noConfusion k23; rfl
  have core : ∀ k' S, hx0 (bx0 0 (W T)) (W T) k' S →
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
          exact ⟨qg0 hd pa.1 pb.1, qg0 hd pa.2.1 pb.2.1, qg0 hd pa.2.2 pb.2.2⟩
        · exact hprop v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvu))
  intro run
  exact core k (l.map W).toFinset run hS
theorem zg0 {T k S} (h : Live false T k S) : Live true T k S := by
  induction h using Live.ind with
  | stop hp => exact Live.stop hp
  | binary hd ha hb hab hf _ ih => exact Live.binary (hd.elim (fun h2 => Or.inr ⟨rfl, by omega⟩) (fun h => Bool.noConfusion h.1)) ha hb hab hf ih
theorem vg0 {f : Row → Row} {r : Nat} {goal : Sig} (nc : ¬v9 (d0 f (observe goal))) :
    ∀ {k : Nat} {S : Finset Sig} (_h : bx0 r goal k S) {roots : List (Wire Row)} {p : Nat} {bank : List (Wire Row)}
      (_hp : Reach true roots p bank) (v : List Sig) (_hv : v.Nodup) (_heq : v.toFinset = S)
      (_hs : ∀ a ∈ v, j0 true bank (d0 f (observe a))),
      ∃ q next, Reach true roots q next ∧ j0 true next (d0 f (observe goal)) ∧
        q + mass ((v.map observe).map (d0 f)) ≤ p + k := by
  classical
  induction r with
  | zero =>
    rintro k S ⟨k', hk, hl⟩ roots p bank hp v hv heq hs
    have hr := d3 f (x2 (zg0 hl) v hv heq)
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
def jg0 (k : Nat) (l : List Nat) (c : CutV) : Bool :=
  match vk0 true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
theorem yg0 {r T Tp k : Nat} {R : List Nat} {l : List Nat} {c : CutV}
    (hTp : Nat.beq (g5 T) Tp = true) (hc : CutP true R Tp c)
    (nd : (l.map W).Nodup) (h : jg0 k l c = true) :
    gx0 r (W T) k (l.map W).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hwt : W Tp = W T ∨ W Tp = neg (W T) := by
    rw [← hTpEq]
    cases ht0 : T.testBit 0
    · left; simp only [ht0, Bool.false_eq_true, ite_false]
    · right; simp only [ht0, ite_true]; change W (Nat.xor T full) = neg (W T); exact xx0 T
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
  unfold jg0 at h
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
    obtain ⟨q, next, hq, hg, hle⟩ := vg0 ncT run hr (l.map W) nd rfl hs_l
    have hqle := loT q next hq hg
    have hsum := bk0 dom l
    have hmeq : ((l.map W).map observe).map (d0 f) = l.map (RF f) := by
      rw [List.map_map, List.map_map]; rfl
    rw [hmeq] at hle
    omega
theorem xg0 (f : Row → Row) (a : Sig) : dk0 f (neg a) = neg (dk0 f a) := by
  apply q5; intro r; rw [bit_neg, bit_rename, bit_rename, bit_neg]
private lemma hg0 {p1 p2 : Nat → Finset Sig → Prop} (f : Row → Row) (onto : Function.Surjective f)
    (hp : ∀ k S, p1 k S → p2 k (S.image (dk0 f))) :
    ∀ {T k S}, hx0 p1 T k S → hx0 p2 (dk0 f T) k (S.image (dk0 f))
  | T, k, S, h => by
    have inj := kz0 f onto
    obtain ⟨fz, fo⟩ := zz0 f
    have pp (v) (p : proper v) : proper (dk0 f v) :=
      ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
    induction k generalizing S with
    | zero =>
      rcases h with ⟨rfl, ht⟩ | ⟨U, a, rfl, ha, hfresh, hprev⟩
      · simp only [Finset.image_singleton]; exact Or.inl ⟨rfl, pp _ ht⟩
      · have fresh' : neg (dk0 f a) ∉ (insert a U).image (dk0 f) := by
          intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm
          exact hfresh (inj (eq.trans (xg0 f a).symm) ▸ hv)
        simp only [Finset.image_insert] at fresh' ⊢
        exact Or.inr ⟨U.image (dk0 f), dk0 f a, rfl, pp _ ha, fresh', by rw [← xg0, ← Finset.image_insert]; exact hp _ _ hprev⟩
    | succ k ih =>
      rcases h with ⟨rfl, ht⟩ | ⟨U, a, rfl, ha, hfresh, hprev⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, ht⟩
      · simp only [Finset.image_singleton]; exact Or.inl ⟨rfl, pp _ ht⟩
      · have fresh' : neg (dk0 f a) ∉ (insert a U).image (dk0 f) := by
          intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm
          exact hfresh (inj (eq.trans (xg0 f a).symm) ▸ hv)
        simp only [Finset.image_insert] at fresh' ⊢
        exact Or.inr (Or.inl ⟨U.image (dk0 f), dk0 f a, rfl, pp _ ha, fresh', by rw [← xg0, ← Finset.image_insert]; exact hp _ _ hprev⟩)
      · have fresh' : bin d (dk0 f a) (dk0 f b) ∉ (insert a (insert b U)).image (dk0 f) := by
          intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm
          exact hfresh (inj (eq.trans (qz0 f d a b).symm) ▸ hv)
        simp only [Finset.image_insert] at fresh' ⊢
        exact Or.inr (Or.inr ⟨U.image (dk0 f), dk0 f a, dk0 f b, d, hd, rfl, pp _ ha, pp _ hb, fun e => hab (inj e), fresh', by rw [← qz0, ← Finset.image_insert]; exact ih _ ht⟩)
theorem bg0 {r T k S} (h : bx0 r T k S) (f : Row → Row) (onto : Function.Surjective f) :
    bx0 r (dk0 f T) k (S.image (dk0 f)) := by
  induction r generalizing T k S with
  | zero => obtain ⟨k', hk, hl⟩ := h; exact ⟨k', hk, vz0 hl f onto⟩
  | succ r ih => exact hg0 f onto (fun _ _ hr => ih hr) h
theorem gg0 {r T k} (l : List Nat) (hT : gz0 T l = true) (s : List Nat)
    (h : gx0 r (W T) k ((s.map (permN l)).map W).toFinset) : gx0 r (W T) k (s.map W).toFinset := by
  simp only [gz0, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (_h : gx0 r (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      gx0 r (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show s.map (permN []) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : gx0 r (W (jz0 i T)) k ((s.map (jz0 i)).map W).toFinset := by
        apply ih hl' (jz0 i T) (s.map (jz0 i))
        have e1 : (s.map (jz0 i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (jz0 i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro run
      have onto : Function.Surjective (sig i) := fun r' => ⟨sig i r', (swap_facts ⟨i, hi⟩ r').2⟩
      have r2 := bg0 run (sig i) onto
      rw [← xz0 i hi T] at r2
      apply hs'
      have e : ((s.map (jz0 i)).map W).toFinset = (s.map W).toFinset.image (dk0 (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, xz0 i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
theorem fg0 {r k : Nat} {T : Sig} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (hNot : 0 < r → ∀ a ∈ ws, ∀ ka : Bool, neg a ∉ ws → proper (neg a) →
      (neg a :: kept ka a (ws.erase a)).length ≤ k + 1 →
      gx0 (r - 1) T k (neg a :: kept ka a (ws.erase a)).toFinset)
    (hBin : 0 < k → ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, d < 2 → ∀ ka kb : Bool, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (c7 ws a b d ka kb).length ≤ k →
      gx0 r T (k - 1) (c7 ws a b d ka kb).toFinset) :
    gx0 r T k ws.toFinset := by
  classical
  have stepNot : ∀ {r' k' S}, S = ws.toFinset → (∃ U a, S = insert a U ∧ proper a ∧ neg a ∉ S ∧ bx0 r' T k' (insert (neg a) U)) →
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
    have sc := kh0 hn_l
    have len : (neg a :: kept ka a rest).length ≤ k + 1 := by
      rw [← List.toFinset_card_of_nodup nd, eq]; exact sc
    exact hNot (Nat.succ_pos _) a am ka fresh hna len (eq.symm ▸ hn_l)
  have stepBin : ∀ {k'}, k = k' + 1 →
      (∀ (l' : Nat) {U a b d}, d < 2 → ws.toFinset = insert a (insert b U) → proper a → proper b → a ≠ b →
        bin d a b ∉ ws.toFinset → bx0 r T l' (insert (bin d a b) U) → l' ≤ k' → False) := by
    intro k' ek l' U a b d hd he ha hb hab hf tail hl
    subst ek
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self ..)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have fresh : bin d a b ∉ ws := fun h => hf (List.mem_toFinset.mpr h)
    have hz := dx0 tail _ (Finset.mem_insert_self ..)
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
    have sc := kh0 tail
    have len : (c7 ws a b d ka kb).length ≤ k' + 1 := by
      rw [← List.toFinset_card_of_nodup nd, eq]; omega
    have tail' : bx0 r T k' (insert (bin d a b) U) := by
      have hadd : ∀ m, bx0 r T (l' + m) (insert (bin d a b) U) := by
        intro m; induction m with
        | zero => exact tail
        | succ m ihm => exact vh0 ihm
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
def cg0 (r_ch k_ch n_ch4 thresh1 nl : Nat) (ch4ms : List (List Ch4M)) (cuts : List (List CutV))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (kid : List Nat) (h : Nat) : Bool :=
  bif Nat.blt h n_ch4 then
    Nat.beq r_ch 1 &&
    (match m6 ch4ms h with
     | some m => db0 kid m
     | none => false)
  else bif Nat.blt h thresh1 then
    (match m6 cuts (Nat.sub h n_ch4) with
     | some c => jg0 k_ch kid c
     | none => false)
  else
    let d := Nat.sub h thresh1
    match nth perms (Nat.div d nl), m6 nx (Nat.mod d nl) with
    | some l, some st =>
      Nat.beq kid.length st.length &&
      (bif l.isEmpty then kid.all (fun w => mem1 w st) else kid.all (fun w => mem1 (permN l w) st))
    | _, _ => false
def pg0 (r_ch k_ch n_ch4 thresh1 nl : Nat) (bpM bpF : kb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx : List (List (List Nat))) (kid : List Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt (Nat.add k_ch 1) kid.length then some hs
  else
    let isFnot := Nat.blt 0 r_ch
    let sep := bif isFnot then xb0 true bpF kid else xb0 false bpM kid
    if sep then some hs
    else match hs with
      | h :: hs' => if cg0 r_ch k_ch n_ch4 thresh1 nl ch4ms cuts perms nx kid h then some hs' else none
      | [] => none
theorem mg0 {T Tp : Nat} {R MTs_m XTs_m MTs_f XTs_f : List Nat} {bpM bpF : kb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)}
    (hTp : Nat.beq (g5 T) Tp = true)
    (hSepM : vb0 T MTs_m XTs_m bpM)
    (hSepF : vb0 T MTs_f XTs_f bpF)
    (hCh4 : ch4s.all (mb0 T) = true)
    (hCut : ∀ c ∈ cuts, CutP true R Tp c)
    (hPerm : perms.all (gz0 T) = true)
    {r_ch k_ch : Nat} {next : List (List Nat)} (hn : fx0 r_ch T k_ch next)
    {kid hs hs' : List Nat} (nd : (kid.map W).Nodup) (sub : ∀ x ∈ kid, x < 2 ^ 64)
    (h : pg0 r_ch k_ch ch4s.length (ch4s.length + cuts.length) next.length bpM bpF
      (p9 (ch4s.map rb0)) (p9 cuts) perms (p9 next) kid hs = some hs') :
    gx0 r_ch (W T) k_ch (kid.map W).toFinset := by
  unfold pg0 at h
  dsimp only at h
  cases hsz : Nat.blt (Nat.add k_ch 1) kid.length
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
    cases hsep : bif Nat.blt 0 r_ch then xb0 true bpF kid else xb0 false bpM kid
    · simp only [hsep, Bool.false_eq_true, ↓reduceIte] at h
      cases hs with
      | nil => cases h
      | cons hd tl =>
        dsimp only at h
        cases hh : cg0 r_ch k_ch ch4s.length (ch4s.length + cuts.length) next.length
            (p9 (ch4s.map rb0)) (p9 cuts) perms (p9 next) kid hd
        · rw [hh] at h; cases h
        · unfold cg0 at hh; dsimp only at hh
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
                    simp only [gz0, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
                  apply gg0 l hsym kid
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
                        exact hdx.1 ⟨y, hy, bz0 l hlt5 he⟩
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
              | some c => rw [hg] at hh; exact yg0 hTp (hCut c (m7 hg)) nd hh
          · rw [h1, Bool.cond_true, Bool.and_eq_true] at hh
            obtain ⟨hr1, hm⟩ := hh
            have er1 : r_ch = 1 := Nat.eq_of_beq_eq_true hr1
            subst er1
            cases hg : m6 (p9 (ch4s.map rb0)) hd with
            | none => rw [hg] at hm; exact Bool.noConfusion hm
            | some m =>
              rw [hg] at hm
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (m7 hg)
              exact kg0 c (List.all_eq_true.mp hCh4 c hc) hm
    · simp only [hsep, ↓reduceIte] at h
      cases hb0 : Nat.blt 0 r_ch
      · rw [hb0, Bool.cond_false] at hsep
        have hr0 : r_ch = 0 := by
          by_contra hrp; have : 0 < r_ch := Nat.pos_of_ne_zero hrp
          have hbt : Nat.blt 0 r_ch = true := Nat.blt_eq.mpr this
          rw [hbt] at hb0; exact Bool.noConfusion hb0
        exact gb0 hSepM (fun _ => hr0) sub hsep
      · rw [hb0, Bool.cond_true] at hsep
        exact gb0 hSepF (fun hh => Bool.noConfusion hh) sub hsep
  · intro run
    have sc := kh0 run
    rw [List.toFinset_card_of_nodup nd, List.length_map] at sc
    rw [Nat.blt_eq] at hsz; simp only [Nat.add_eq] at hsz
    omega
def rg0 (r_ch k n_ch4 thresh1 nl_not : Nat) (bpM bpF : kb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not : List (List (List Nat))) (rest : List Nat) (a z : Nat) (ka : Bool) (hs : List Nat) : Option (List Nat) :=
  pg0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not (ph0 rest a z ka) hs
def dg0 (r_ch k n_ch4 thresh1 nl_not : Nat) (bpM bpF : kb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not : List (List (List Nat))) (s : List Nat) (a : Nat) (pref as hs : List Nat) : Option (List Nat) :=
  let z := Nat.xor a full
  if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
  else match rg0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not (pref ++ as) a z true hs with
    | none => none
    | some hs1 => rg0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not (pref ++ as) a z false hs1
def qf0 (r_ch k n_ch4 thresh1 nl_not : Nat) (bpM bpF : kb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not : List (List (List Nat))) (s pref : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], hs => some hs
  | a :: as, hs =>
    match dg0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s a pref as hs with
    | none => none
    | some hs' => qf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s (a :: pref) as hs'
def kf0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : kb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (hs : List Nat) : Option (List Nat) :=
  pg0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (p4 rest a b z ka kb) hs
def zf0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : kb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (s : List Nat) (a b z : Nat) (pref bs hs : List Nat) : Option (List Nat) :=
  if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
  else match kf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (pref ++ bs) a b z true true hs with
    | none => none
    | some hs1 =>
    match kf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (pref ++ bs) a b z true false hs1 with
    | none => none
    | some hs2 =>
    match kf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (pref ++ bs) a b z false true hs2 with
    | none => none
    | some hs3 => kf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (pref ++ bs) a b z false false hs3
def vf0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : kb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (s : List Nat) (a b : Nat) (pref bs hs : List Nat) : Option (List Nat) :=
  match zf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a b (Nat.land a b) pref bs hs with
  | none => none
  | some hs1 => zf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a b (Nat.lor a b) pref bs hs1
def jf0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : kb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (s : List Nat) (a : Nat) (pref : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], hs => some hs
  | b :: bs, hs =>
    match vf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a b pref bs hs with
    | none => none
    | some hs' => jf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a (b :: pref) bs hs'
def yf0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : kb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (s pref : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], hs => some hs
  | a :: as, hs =>
    match jf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a pref as hs with
    | none => none
    | some hs' => yf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s (a :: pref) as hs'
def xf0 (r T k n_ch4 thresh1 nl_not nl_bin : Nat) (bpM bpF : kb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not nx_bin : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let hs1 := if Nat.blt 0 r then qf0 (Nat.sub r 1) k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s [] s hs else some hs
    match hs1 with
    | none => none
    | some hs2 =>
      if Nat.blt 0 k then yf0 r (Nat.sub k 1) n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s [] s hs2 else some hs2
def hf0 (r T k n_ch4 thresh1 nl_not nl_bin : Nat) (bpM bpF : kb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not nx_bin : List (List (List Nat))) : List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match xf0 r T k n_ch4 thresh1 nl_not nl_bin bpM bpF ch4ms cuts perms nx_not nx_bin s hs with
    | none => false
    | some hs' => hf0 r T k n_ch4 thresh1 nl_not nl_bin bpM bpF ch4ms cuts perms nx_not nx_bin ss hs'
theorem bf0 {r_ch k n_ch4 thresh1 nl_not : Nat} {bpM bpF : kb0}
    {ch4ms : List (List Ch4M)} {cuts : List (List CutV)} {perms : List (List Nat)}
    {nx_not : List (List (List Nat))} {s : List Nat} :
    ∀ (as pref hs hs_out : List Nat),
    qf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s pref as hs = some hs_out →
    ∀ a ∈ as, ∃ (rest hs' hs_r : List Nat), (a :: rest).Perm (pref ++ as) ∧
      dg0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s a [] rest hs' = some hs_r := by
  intro as
  induction as with
  | nil => intro _ _ _ _ a ha; cases ha
  | cons hd tl ih =>
    intro pref hs hs_out hgo a ha
    unfold qf0 at hgo
    cases ht : dg0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s hd pref tl hs with
    | none => rw [ht] at hgo; cases hgo
    | some hs1 =>
      rw [ht] at hgo; dsimp only at hgo
      rcases List.mem_cons.mp ha with rfl | ha
      · refine ⟨pref ++ tl, hs, hs1, List.perm_middle.symm, ?_⟩
        simpa only [dg0, List.nil_append] using ht
      · obtain ⟨rest, hs', hs_r, hp', htr'⟩ := ih (hd :: pref) hs1 hs_out hgo a ha
        exact ⟨rest, hs', hs_r, hp'.trans List.perm_middle.symm, htr'⟩
theorem gf0 {r k_ch n_ch4 thresh1 nl_bin : Nat} {bpM bpF : kb0}
    {ch4ms : List (List Ch4M)} {cuts : List (List CutV)} {perms : List (List Nat)}
    {nx_bin : List (List (List Nat))} {s : List Nat} {a : Nat} :
    ∀ (bs pref hs hs_out : List Nat),
    jf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a pref bs hs = some hs_out →
    ∀ b ∈ bs, ∃ (rest hs' hs_r : List Nat), (b :: rest).Perm (pref ++ bs) ∧
      vf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a b [] rest hs' = some hs_r := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ b hb; cases hb
  | cons hd tl ih =>
    intro pref hs hs_out hgo b hb
    unfold jf0 at hgo
    cases hp : vf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a hd pref tl hs with
    | none => rw [hp] at hgo; cases hgo
    | some hs1 =>
      rw [hp] at hgo; dsimp only at hgo
      rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨pref ++ tl, hs, hs1, List.perm_middle.symm, ?_⟩
        simpa only [vf0, zf0, List.nil_append] using hp
      · obtain ⟨rest, hs', hs_r, hpm, hpk⟩ := ih (hd :: pref) hs1 hs_out hgo b hb
        exact ⟨rest, hs', hs_r, hpm.trans List.perm_middle.symm, hpk⟩
theorem ff0 {r k_ch n_ch4 thresh1 nl_bin : Nat} {bpM bpF : kb0}
    {ch4ms : List (List Ch4M)} {cuts : List (List CutV)} {perms : List (List Nat)}
    {nx_bin : List (List (List Nat))} {s : List Nat} :
    ∀ (as pref hs hs_out : List Nat),
    yf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s pref as hs = some hs_out →
    ∀ x ∈ as, ∀ y ∈ as, x ≠ y →
      (∃ (rest hs' hs_r : List Nat), (x :: y :: rest).Perm (pref ++ as) ∧
        vf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s x y [] rest hs' = some hs_r) ∨
      (∃ (rest hs' hs_r : List Nat), (y :: x :: rest).Perm (pref ++ as) ∧
        vf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s y x [] rest hs' = some hs_r) := by
  intro as
  induction as with
  | nil => intro _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro pref hs hs_out hgo x hx y hy hxy
    unfold yf0 at hgo
    cases hb : jf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s hd pref tl hs with
    | none => rw [hb] at hgo; cases hgo
    | some hs1 =>
      rw [hb] at hgo; dsimp only at hgo
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · obtain ⟨rest, hs', hs_r, hpm, hpk⟩ := gf0 tl pref hs hs1 hb y hy'
        exact Or.inl ⟨rest, hs', hs_r, (List.Perm.cons x hpm).trans List.perm_middle.symm, hpk⟩
      · obtain ⟨rest, hs', hs_r, hpm, hpk⟩ := gf0 tl pref hs hs1 hb x hx'
        exact Or.inr ⟨rest, hs', hs_r, (List.Perm.cons y hpm).trans List.perm_middle.symm, hpk⟩
      · obtain (⟨rest, hs', hs_r, hpm, hpk⟩ | ⟨rest, hs', hs_r, hpm, hpk⟩) := ih (hd :: pref) hs1 hs_out hgo x hx' y hy' hxy
        · exact Or.inl ⟨rest, hs', hs_r, hpm.trans List.perm_middle.symm, hpk⟩
        · exact Or.inr ⟨rest, hs', hs_r, hpm.trans List.perm_middle.symm, hpk⟩
theorem cf0 {r T Tp k : Nat} {R MTs_m XTs_m MTs_f XTs_f : List Nat} {bpM bpF : kb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)}
    {next_not next_bin : List (List Nat)} {s hs hs_out : List Nat}
    (hT : T < 2 ^ 64)
    (hTp : Nat.beq (g5 T) Tp = true)
    (hSepM : vb0 T MTs_m XTs_m bpM)
    (hSepF : vb0 T MTs_f XTs_f bpF)
    (hCh4 : ch4s.all (mb0 T) = true)
    (hCut : ∀ c ∈ cuts, CutP true R Tp c)
    (hPerm : perms.all (gz0 T) = true)
    (hN : 0 < r → fx0 (r - 1) T k next_not)
    (hB : 0 < k → fx0 r T (k - 1) next_bin)
    (h : xf0 r T k ch4s.length (ch4s.length + cuts.length) next_not.length next_bin.length bpM bpF
      (p9 (ch4s.map rb0)) (p9 cuts) perms (p9 next_not) (p9 next_bin) s hs = some hs_out) :
    gx0 r (W T) k (s.map W).toFinset := by
  unfold xf0 at h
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
    cases h1 : (if Nat.blt 0 r then qf0 (Nat.sub r 1) k ch4s.length (ch4s.length + cuts.length) next_not.length
        bpM bpF (p9 (ch4s.map rb0)) (p9 cuts) perms (p9 next_not) s [] s hs else some hs) with
    | none => rw [h1] at h; cases h
    | some hs2 =>
      rw [h1] at h; dsimp only at h
      apply fg0 ndW hTm
      · intro hr a' ha' ka fresh hprop hlen
        have hlt_r : Nat.blt 0 r = true := Nat.blt_eq.mpr hr
        simp only [hlt_r, ite_true] at h1
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨rest, hs', hs_r, hperm, htr⟩ := bf0 s [] hs hs2 h1 a ham
        rw [List.nil_append] at hperm
        set z := Nat.xor a full
        have hWz : W z = neg (W a) := xx0 a
        have hnot0 : W z ≠ zero := hWz.symm ▸ hprop.1
        have hnot1 : W z ≠ one := hWz.symm ▸ hprop.2
        have hfz : W z ∉ s.map W := hWz.symm ▸ fresh
        have hns := r8 hnot0 hnot1 hfz
        unfold dg0 at htr
        dsimp only at htr
        dsimp only [z] at hns
        simp only [hns, Bool.false_eq_true, ite_false, List.nil_append] at htr
        have rp : ((s.map W).erase (W a)).Perm (rest.map W) := by
          have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1; exact e1.symm
        have ndp : ((a :: rest).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
        simp only [List.map_cons, List.nodup_cons] at ndp
        have nk : (mh0 rest a z ka).Nodup := by
          refine List.nodup_cons.mpr ⟨?_, y9 ka (W a) _ ndp.2 ndp.1⟩
          intro hm; apply hfz
          rcases mem_kept hm with e | e
          · rw [e]; exact List.mem_map_of_mem ham
          · exact (hperm.map W).mem_iff.mp (List.mem_cons_of_mem _ e)
        have sub : ∀ x ∈ ph0 rest a z ka, x < 2 ^ 64 := by
          intro x hx
          rcases mem_kidNotRaw hx with hxz | ⟨_, hxa⟩ | hx
          · rw [hxz]; exact Nat.xor_lt_two_pow (lt a ham) yx0
          · rw [hxa]; exact lt a ham
          · exact lt x (hperm.mem_iff.mp (List.mem_cons_of_mem _ hx))
        have hn_r := hN hr
        have runBr : ∀ {hsA hsB}, rg0 (Nat.sub r 1) k ch4s.length (ch4s.length + cuts.length) next_not.length
            bpM bpF (p9 (ch4s.map rb0)) (p9 cuts) perms (p9 next_not) rest a z ka hsA = some hsB →
            gx0 (r - 1) (W T) k (mh0 rest a z ka).toFinset := by
          intro hsA hsB hbr
          rw [← rh0]
          exact mg0 hTp hSepM hSepF hCh4 hCut hPerm hn_r (qb0 nk) sub hbr
        have e_set : (neg (W a) :: kept ka (W a) ((s.map W).erase (W a))).toFinset = (mh0 rest a z ka).toFinset := by
          unfold mh0; rw [hWz]; ext v
          cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
        rw [e_set]
        cases hcb : rg0 (Nat.sub r 1) k ch4s.length (ch4s.length + cuts.length) next_not.length
            bpM bpF (p9 (ch4s.map rb0)) (p9 cuts) perms (p9 next_not) rest a z true hs' with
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
            vf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
              bpM bpF (p9 (ch4s.map rb0)) (p9 cuts) perms (p9 next_bin) s p1 p2 [] rest hs' = some hs_r →
            o < 2 → W (nb o p1 p2) = bin d (W a) (W c) →
            p1 < 2 ^ 64 → p2 < 2 ^ 64 →
            gx0 r (W T) (k - 1) (kidW rest p1 p2 (nb o p1 p2) ja jb).toFinset := by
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
              zf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
                bpM bpF (p9 (ch4s.map rb0)) (p9 cuts) perms (p9 next_bin) s p1 p2 z [] rest hsA = some hsB →
              gx0 r (W T) (k - 1) (kidW rest p1 p2 z ja jb).toFinset := by
            intro hsA hsB hop
            unfold zf0 at hop
            simp only [hns, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hop
            cases h1' : kf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
                bpM bpF (p9 (ch4s.map rb0)) (p9 cuts) perms (p9 next_bin) rest p1 p2 z true true hsA with
            | none => rw [h1'] at hop; cases hop
            | some hs1 =>
              rw [h1'] at hop; dsimp only at hop
              cases h2' : kf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
                  bpM bpF (p9 (ch4s.map rb0)) (p9 cuts) perms (p9 next_bin) rest p1 p2 z true false hs1 with
              | none => rw [h2'] at hop; cases hop
              | some hs2 =>
                rw [h2'] at hop; dsimp only at hop
                cases h3' : kf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
                    bpM bpF (p9 (ch4s.map rb0)) (p9 cuts) perms (p9 next_bin) rest p1 p2 z false true hs2 with
                | none => rw [h3'] at hop; cases hop
                | some hs3 =>
                  rw [h3'] at hop; dsimp only at hop
                  rw [← p5]
                  cases ja <;> cases jb
                  · exact mg0 hTp hSepM hSepF hCh4 hCut hPerm hn_b (p7 nk) sub hop
                  · exact mg0 hTp hSepM hSepF hCh4 hCut hPerm hn_b (p7 nk) sub h3'
                  · exact mg0 hTp hSepM hSepF hCh4 hCut hPerm hn_b (p7 nk) sub h2'
                  · exact mg0 hTp hSepM hSepF hCh4 hCut hPerm hn_b (p7 nk) sub h1'
          unfold vf0 at hpk
          cases hr0 : zf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
              bpM bpF (p9 (ch4s.map rb0)) (p9 cuts) perms (p9 next_bin) s p1 p2 (Nat.land p1 p2) [] rest hs' with
          | none => rw [hr0] at hpk; cases hpk
          | some hs1 =>
            rw [hr0] at hpk; dsimp only at hpk
            rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl
            · have ez : z = Nat.land p1 p2 := rfl
              rw [ez] at runOp; exact runOp hr0
            · have ez : z = Nat.lor p1 p2 := rfl
              rw [ez] at runOp; exact runOp hpk
        have hpairs := ff0 s [] hs2 hs_out h a ham c hcm hac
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
theorem pf0 {r T Tp k : Nat} {R MTs_m XTs_m MTs_f XTs_f : List Nat} {bpM bpF : kb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)}
    {next_not next_bin : List (List Nat)}
    (hT : T < 2 ^ 64)
    (hTp : Nat.beq (g5 T) Tp = true)
    (hSepM : vb0 T MTs_m XTs_m bpM)
    (hSepF : vb0 T MTs_f XTs_f bpF)
    (hCh4 : ch4s.all (mb0 T) = true)
    (hCut : ∀ c ∈ cuts, CutP true R Tp c)
    (hPerm : perms.all (gz0 T) = true)
    (hN : 0 < r → fx0 (r - 1) T k next_not)
    (hB : 0 < k → fx0 r T (k - 1) next_bin) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    hf0 r T k ch4s.length (ch4s.length + cuts.length) next_not.length next_bin.length bpM bpF
      (p9 (ch4s.map rb0)) (p9 cuts) perms (p9 next_not) (p9 next_bin) Ws hs = true →
    fx0 r T k Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold hf0 at hl
    cases h1 : xf0 r T k ch4s.length (ch4s.length + cuts.length) next_not.length next_bin.length bpM bpF
        (p9 (ch4s.map rb0)) (p9 cuts) perms (p9 next_not) (p9 next_bin) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact cf0 hT hTp hSepM hSepF hCh4 hCut hPerm hN hB h1
      · exact pf0 hT hTp hSepM hSepF hCh4 hCut hPerm hN hB ss hs' hl st hst
def CfgR (T Tp : Nat) (R MTs_m XTs_m : List Nat) (bpM : kb0) (MTs_f XTs_f : List Nat) (bpF : kb0)
    (ch4s : List Ch4D) (cuts : List CutV) (perms : List (List Nat))
    (n0 n1 : Nat) (ch4ms : List (List Ch4M)) (cuts16 : List (List CutV)) : Prop :=
  T < 2 ^ 64 ∧ Nat.beq (g5 T) Tp = true ∧
  vb0 T MTs_m XTs_m bpM ∧ vb0 T MTs_f XTs_f bpF ∧
  ch4s.all (mb0 T) = true ∧ (∀ c ∈ cuts, CutP true R Tp c) ∧ perms.all (gz0 T) = true ∧
  n0 = ch4s.length ∧ n1 = ch4s.length + cuts.length ∧
  ch4ms = p9 (ch4s.map rb0) ∧ cuts16 = p9 cuts
theorem mf0 {T Tp : Nat} {R MTs_m XTs_m : List Nat} {bpM : kb0} {MTs_f XTs_f : List Nat} {bpF : kb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)} {n0 n1 : Nat}
    (hT : decide (T < 2 ^ 64) = true) (hTp : Nat.beq (g5 T) Tp = true)
    (hSM : zb0 T MTs_m XTs_m bpM = true)
    (hSF : zb0 T MTs_f XTs_f bpF = true)
    (hCh4 : ch4s.all (mb0 T) = true) (hCut : ∀ c ∈ cuts, CutP true R Tp c) (hPerm : perms.all (gz0 T) = true)
    (hn0 : n0 = ch4s.length) (hn1 : n1 = ch4s.length + cuts.length) :
    CfgR T Tp R MTs_m XTs_m bpM MTs_f XTs_f bpF ch4s cuts perms n0 n1 (p9 (ch4s.map rb0)) (p9 cuts) :=
  ⟨of_decide_eq_true hT, hTp, jb0 hSM, jb0 hSF, hCh4, hCut, hPerm, hn0, hn1, rfl, rfl⟩
theorem rf0 {r T Tp k n0 n1 nl_not nl_bin : Nat}
    {R MTs_m XTs_m : List Nat} {bpM : kb0} {MTs_f XTs_f : List Nat} {bpF : kb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)}
    {ch4ms : List (List Ch4M)} {cuts16 : List (List CutV)}
    {next_not next_bin Wpart : List (List Nat)} {nx_not nx_bin : List (List (List Nat))}
    (hs : List Nat)
    (hC : CfgR T Tp R MTs_m XTs_m bpM MTs_f XTs_f bpF ch4s cuts perms n0 n1 ch4ms cuts16)
    (hN : 0 < r → fx0 (r - 1) T k next_not)
    (hB : 0 < k → fx0 r T (k - 1) next_bin)
    (hn_not : nl_not = next_not.length) (hn_bin : nl_bin = next_bin.length)
    (hxn : nx_not = p9 next_not) (hxb : nx_bin = p9 next_bin)
    (h : hf0 r T k n0 n1 nl_not nl_bin bpM bpF ch4ms cuts16 perms nx_not nx_bin Wpart hs = true) :
    fx0 r T k Wpart := by
  obtain ⟨hT, hTp, hSM, hSF, hCh4, hCut, hPerm, e0, e1, ec, ecuts⟩ := hC
  subst e0 e1 ec ecuts hn_not hn_bin hxn hxb
  exact pf0 hT hTp hSM hSF hCh4 hCut hPerm hN hB Wpart hs h
theorem df0 {r T K W'} (hI : fx0 r T K W')
    (h : W'.contains ([0, 1, 2, 3, 4, 5].map xN) = true) :
    gx0 r (W T) K (f5 [0, 1, 2, 3, 4, 5]).toFinset := by
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI ([0, 1, 2, 3, 4, 5].map xN) h
  simpa only [f5, List.map_map, Function.comp_def] using this
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := f5 [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem qc0 : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem kc0 (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← qc0, List.map_ofFn]; rfl
theorem zc0 : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
theorem vc0 (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (c6 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (c6 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (c6 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (c6 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (c6 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (c6 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (vc0 r)
  rw [he]; exact zc0 r
theorem jc0 (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem yc0 (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← v6, v8 _ _ _ (fun g hg => (h g hg).1), kc0]; rfl
def xc0 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem hc0 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (xc0 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [vc0]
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
theorem bc0 (x : Fin 6 → Bool) :
    sample (xc0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [hc0]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem gc0 {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← bc0 x]
  change (C.wires (List.ofFn (sample (xc0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← yc0 C h C.output (xc0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', jc0]
theorem fc0 {T_raw : Nat} {E} (hB : f6 (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := f8 hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (yc0 C legal C.output r).trans ((computes (sample r)).trans (jc0 T_raw r).symm)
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
theorem cc0 {u : Bool} {T L : Nat} {E} (hB : f6 T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (f8 hB).2.2.1
  have steps := x2 run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := y3 (g4 (f8 hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem pc0 (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem mc0 (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact pc0 g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma rc0 (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
private lemma dc0 (gs : List Gate)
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
private lemma qp0 (gs : List Gate) (h : gs.countP isNot = 1) :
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
private lemma kp0 (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma zp0 (p q : Nat) (hle : p &&& q = p) :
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
private lemma vp0 {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma jp0 (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
def yp0 (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma xp0 {T p0 p1 p2 p3 : Nat} (hnm : yp0 T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [yp0, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  by_contra hlt2
  have hle1 : C.gates.countP isNot ≤ 1 := by omega
  let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
  have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
    intro p hp
    rw [correct]; unfold fOf; have := zc0 ⟨p, hp⟩; simp only at this; rw [this]
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      mc0 C.gates (dc0 C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (zp0 p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  · have h1 : C.gates.countP isNot = 1 := by omega
    obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := qp0 C.gates h1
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
      mc0 pre (dc0 pre lgpre hpre) (x p0) (x p1) rfl (zp0 p0 p1 h01)
    have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
      mc0 pre (dc0 pre lgpre hpre) (x p1) (x p2) rfl (zp0 p1 p2 h12)
    have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
      mc0 pre (dc0 pre lgpre hpre) (x p2) (x p3) rfl (zp0 p2 p3 h23)
    have l01 : (preW p0).length = (preW p1).length := by
      dsimp only [preW, stepW]; rw [kp0, kp0]; simp only [x, List.length_ofFn]
    have l23 : (preW p2).length = (preW p3).length := by
      dsimp only [preW, stepW]; rw [kp0, kp0]; simp only [x, List.length_ofFn]
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        by_contra hv2t
        have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
        have := jp0 g hgop hpre12 h2t
        change gval p1 = true at this
        rw [hv1] at this; exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        by_contra hv3t
        have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
        have := jp0 g hgop hpre23 h3t
        change gval p2 = true at this
        rw [hv2] at this; exact Bool.noConfusion this
      have hstep23 := vp0 l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply mc0 post (dc0 post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
        rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := jp0 g hgop hpre01 hv1
      have hstep01 := vp0 l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply mc0 post (dc0 post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
        rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
theorem bp0 {T_raw Tp : Nat} {E} (hTp : Nat.beq (g5 T_raw) Tp = true)
    (hB : f6 Tp [0, 1, 2, 3, 4, 5] E = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    {r k : Nat} (hr : C.gates.countP isNot ≤ r) (hk : C.gates.countP (fun g => !isNot g) ≤ k)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    bx0 r (W T_raw) k theInputs.toFinset := by
  have b := f8 hB
  have hTpEq : (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) = Tp := Nat.eq_of_beq_eq_true hTp
  have hp_raw : proper (W T_raw) := by
    have hp_tp := b.2.2.2.2.2
    rw [← hTpEq] at hp_tp
    cases hb0 : T_raw.testBit 0
    · simp only [hb0, Bool.false_eq_true, ite_false] at hp_tp; exact hp_tp
    · simp only [hb0, ite_true] at hp_tp
      change proper (W (Nat.xor T_raw full)) at hp_tp
      rw [xx0] at hp_tp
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
      rw [xx0, bit_neg, bit_neg, eq]
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r' : Row := ⟨j, hj⟩
    exact (yc0 C legal C.output r').trans ((computes (sample r')).trans (jc0 T_raw r').symm)
  have hout : W T_raw ∈ execute C.gates theInputs := by
    cases h : (execute C.gates theInputs)[C.output]? with
    | none => exact False.elim (hp_raw.1 (by rw [← goalEq, List.getD_eq_getElem?_getD, h]; rfl))
    | some x =>
      have hx : W T_raw = x := by rw [← goalEq, List.getD_eq_getElem?_getD, h]; rfl
      rw [hx]; exact List.mem_of_getElem? h
  obtain ⟨S, hS, sub⟩ := ch0 C.gates theInputs legal hr hk hp_raw hout
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨p, q, hdiff, hiso⟩ := ess_raw a (List.mem_toFinset.mp ha)
      exact hh0 hS theInputs a sub p q hdiff hiso
  exact eq ▸ hS
theorem gp0 {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (g5 T) Tp = true)
    (hnm : yp0 T p0 p1 p2 p3 = true)
    (hB : f6 Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 3))
    (hr : gx0 2 (W T) (V - 3) theInputs.toFinset)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : f6 (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := xp0 hnm C legal correct
  have hsum := rc0 C.gates
  by_cases hn2 : C.gates.countP isNot = 2
  · exact hr (bp0 hTp hB C legal (by omega) (by omega) correct)
  · have h3 : 3 ≤ C.gates.countP isNot := by omega
    obtain ⟨k, hk, run⟩ := fc0 hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
    exact cc0 hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 12297829382473034410
def w1 : Nat := 17506321826814554866
def w2 : Nat := 12153149036796881064
def w3 : Nat := 17361641481138401520
def w4 : Nat := 9838263505978427528
def w5 : Nat := 2459565876494606882
def w6 : Nat := 18229723555195321596
def w7 : Nat := 868082074056920076
def w8 : Nat := 14757395258967641292
def w9 : Nat := 1012762419733073422
def w10 : Nat := 17216961135462248174
def w11 : Nat := 723401728380766730
def w12 : Nat := 18374966859414961920
def w13 : Nat := 67555025218437360
def w14 : Nat := 17365019232399323388
def w15 : Nat := 17940362863843014904
def w16 : Nat := 2497847057451721386
def w17 : Nat := 18226345803934399728
def w18 : Nat := 14699973487531969536
def w19 : Nat := 57421771435671756
def w20 : Nat := 17294086455919964160
def w21 : Nat := 18082228416801733360
def w22 : Nat := 11719107999768421026
def w23 : Nat := 17364456273855836410
def w24 : Nat := 768438411859724970
def w25 : Nat := 18442521884633399280
def w26 : Nat := 11574427654092267680
def w27 : Nat := 12249977906276641280
def w28 : Nat := 47851476196393130
def w29 : Nat := 14178673876263027908
def w30 : Nat := 4919131752989213764
def w31 : Nat := 18085043209519168250
def w32 : Nat := 18413248040372076424
def w33 : Nat := 17149969068787297792
def w34 : Nat := 66992066674950382
def w35 : Nat := 18422818335611355050
def w36 : Nat := 6124988953138320640
def w37 : Nat := 18432388630850633676
def w38 : Nat := 3674993371882992384
def w39 : Nat := 3689517697150995660
def w40 : Nat := 13889154236760993840
def w41 : Nat := 18446462603027742720
def w42 : Nat := 14770906264011328764
def w43 : Nat := 18446463633819894000
def w44 : Nat := 18378908608601456640
def w45 : Nat := 14703351238792891404
def w46 : Nat := 264913582878960
def w47 : Nat := 868294004923223244
def w48 : Nat := 18374967890207113200
def w49 : Nat := 18446742978492890880
def w50 : Nat := 13889313184910721216
def w51 : Nat := 3472328296227680304
def w52 : Nat := 17361376567555522560
def w53 : Nat := 71776119077928960
def w54 : Nat := 14757170082422194176
def w55 : Nat := 18446687779573189836
def w56 : Nat := 71776995251257548
def w57 : Nat := 17361429550272098352
def w58 : Nat := 225176545447116
def w59 : Nat := 3689292520605548544
def w60 : Nat := 13889366167627297008
def w61 : Nat := 67553994426286080
def w62 : Nat := 1030792151280
def w63 : Nat := 18229670572478745804
def w64 : Nat := 18442520853841248000
def w65 : Nat := 17361640450346250240
def w66 : Nat := 17294087486712115440
def w67 : Nat := 12731870419501494448
def w68 : Nat := 17072280789786094828
def w69 : Nat := 3038287259199220266
def w70 : Nat := 3617008641903833650
def w71 : Nat := 5787213827046133840
def w72 : Nat := 280375465148160
def w73 : Nat := 1085097073538173450
def w74 : Nat := 14771675569963632810
def w75 : Nat := 3684563667122271010
def w76 : Nat := 14766965554206919918
def w77 : Nat := 4340405955058219064
def w78 : Nat := 13310591802206107832
def w79 : Nat := 4254277713131092746
def w80 : Nat := 18446650250148948650
def w81 : Nat := 14974339614826793610
def w82 : Nat := 16348879061405328098
def w83 : Nat := 4543638404483399438
def w84 : Nat := 12659524727630441130
def w85 : Nat := 14902075604643794638
def w86 : Nat := 3675556330426479362
def w87 : Nat := 4557407708860328490
def w88 : Nat := 17578380520380888050
def w89 : Nat := 13901135314323947754
def w90 : Nat := 913681716079365294
def w91 : Nat := 4340410370284600380
def w92 : Nat := 14974414673675275982
def w93 : Nat := 13889317600137102532
def w94 : Nat := 868077658830538760
def w95 : Nat := 217019414707634690
def w96 : Nat := 13902753477612830880
def w97 : Nat := 868922092350801930
def w98 : Nat := 17723336826295808240
def w99 : Nat := 15408433634571829440
def w100 : Nat := 16927600444109941482
def w101 : Nat := 18429010879589711808
def w102 : Nat := 6148820867675914240
def w103 : Nat := 1519120449661108224
def w104 : Nat := 1085086035472220160
def w105 : Nat := 6148891511298015296
def w106 : Nat := 4539697694678990592
def w107 : Nat := 14974399220382941376
def w108 : Nat := 6221254864074593878
def w109 : Nat := 6076574518398440532
def w110 : Nat := 18375529817958448898
def w111 : Nat := 14771737443262513392
def w112 : Nat := 18378344610675883788
def w113 : Nat := 14974187289516638208
def w114 : Nat := 9982943851654580874
def w115 : Nat := 17289225145645247146
def w116 : Nat := 17348130476094714048
def w117 : Nat := 18446515585744318512
def w118 : Nat := 1084258154755919628
def w119 : Nat := 18080539541171272426
def w120 : Nat := 18446727516610621680
def w121 : Nat := 18432372086636605632
def w122 : Nat := 14355429974016048
def w123 : Nat := 506373483220369408
def w124 : Nat := 7378697629483820646
def w125 : Nat := 8391460049216894068
def w126 : Nat := 13513256877861419912
def w127 : Nat := 10344636989198796936
def w128 : Nat := 3327647950551526958
def w129 : Nat := 16204198715729174752
def w130 : Nat := 18378907569219370766
def w131 : Nat := 17366145149486297344
def w132 : Nat := 940407897409257472
def w133 : Nat := 15046755950319947984
def w134 : Nat := 17651002172490708212
def w135 : Nat := 3399973773903864354
def w136 : Nat := 18394107449893519172
def w137 : Nat := 5497853135693827148
def w138 : Nat := 6510615555426900570
def w139 : Nat := 6655295901103053916
def w140 : Nat := 12442509728149187756
def w141 : Nat := 14468034567615334600
def w142 : Nat := 4195730024608447034
def w143 : Nat := 14612714913291487946
def w144 : Nat := 3530875984750326016
def w145 : Nat := 18377781652132396810
def w146 : Nat := 15914838024376868060
def w147 : Nat := 18436892299198529500
def w148 : Nat := 2522054274821661440
def w149 : Nat := 18397485201154441040
def w150 : Nat := 3679497040230888208
def w151 : Nat := 12649678472152395660
def w152 : Nat := 8309268101867795280
def w153 : Nat := 14738254668489084040
def w154 : Nat := 18228597638108347640
def w155 : Nat := 18225219886847425772
def w156 : Nat := 14974134298210127822
def w157 : Nat := 18230286513738808574
def w158 : Nat := 868645032600407054
def w159 : Nat := 18227471721021373684
def w160 : Nat := 14719114078010526788
def w161 : Nat := 3472891254771167282
def w162 : Nat := 18220716218499529948
def w163 : Nat := 17316604797659443280
def w164 : Nat := 18182435037542415444
def w165 : Nat := 3511172435728281786
def w166 : Nat := 8463724059399893040
def w167 : Nat := 4557361348983324672
def w168 : Nat := 15408221703705526272
def w169 : Nat := 18446674533894045888
def w170 : Nat := 4543075445939912460
def w171 : Nat := 17564306556793713600
def w172 : Nat := 6148909172203540560
def w173 : Nat := 4557414331699900464
def w174 : Nat := 18374403900871474942
def w175 : Nat := 144680345676153346
def w176 : Nat := 18398611118241414996
def w177 : Nat := 12587190073825341102
def w178 : Nat := 17510262536618963712
def w179 : Nat := 18413810998915563402
def w180 : Nat := 6148838528581439504
def w181 : Nat := 18446727310452191424
def w182 : Nat := 8102099357864587376
def w183 : Nat := 10127624197330734220
def w184 : Nat := 17339123139398922400
def w185 : Nat := 1083695196212432650
def w186 : Nat := 18445899635894321148
def w187 : Nat := 70932776479359228
def w188 : Nat := 13455272147882261178
def w189 : Nat := 17307597460963651632
def w190 : Nat := 14754017507706719424
def w191 : Nat := 3688504376926679856
def w192 : Nat := 18446744069414584320
def w193 : Nat := 6158484986475795831
def w194 : Nat := 14757395259018170319
def w195 : Nat := 18432388626559008768
def w196 : Nat := 252645135
def w197 : Nat := 6158484986475773952
def w198 : Nat := 18084480250975681272
def w199 : Nat := 18446744072275667592
def w200 : Nat := 18432388629420092040
def w201 : Nat := 14355444205113456
def w202 : Nat := 18445899635810171640
def w203 : Nat := 18432388629504438159
def w204 : Nat := 14757395258984615375
def w205 : Nat := 14355444289459575
def w206 : Nat := 12302614458508749482
def w207 : Nat := 18229723555245850623
def w208 : Nat := 844437815033856
def w209 : Nat := 14758239696799649231
def w210 : Nat := 844437899379975
def w211 : Nat := 14758014507369299968
def w212 : Nat := 18433233067235125896
def w213 : Nat := 5796221163741925488
def w214 : Nat := 6158484985041911808
def w215 : Nat := 6158484986187236420
def w216 : Nat := 18446744073709486080
def w217 : Nat := 18446744072850558156
def w218 : Nat := 15996748492165663948
def w219 : Nat := 18446744073456906480
def w220 : Nat := 18441958925804695278
def w221 : Nat := 1433884023
def w222 : Nat := 362263822733870343
def w223 : Nat := 18446744073423220462
def w224 : Nat := 12288259087233755784
def w225 : Nat := 18446744073709529736
def w226 : Nat := 6149477649780004183
def w227 : Nat := 844438067678991
def w228 : Nat := 17216961134889585868
def w229 : Nat := 18446744072277895850
def w230 : Nat := 844439246820695
def w231 : Nat := 14355443144134963
def w232 : Nat := 18432388630565416652
def w233 : Nat := 18446744073625205496
def w234 : Nat := 84346119
def w235 : Nat := 18446744073420992204
def w236 : Nat := 288559411
def w237 : Nat := 9570296384603238
def w238 : Nat := 13511006390079600
def w239 : Nat := 14355225246105600
def w240 : Nat := 6158484986189464678
def w241 : Nat := 18441958924659370666
def w242 : Nat := 18446744070848446464
def w243 : Nat := 6158391016886304768
def w244 : Nat := 18446556572617211904
def w245 : Nat := 6153699838856156518
def w246 : Nat := 375774827777557815
def w247 : Nat := 18446744073706209228
def w248 : Nat := 1229782938483105567
def w249 : Nat := 14355443111366463
def w250 : Nat := 6148914691238745463
def w251 : Nat := 1229782938249531699
def w252 : Nat := 361700864193660215
def w253 : Nat := 12297829379609722880
def w254 : Nat := 18441958926089912302
def w255 : Nat := 4785147872218911
def w256 : Nat := 1229782938280989459
def w257 : Nat := 4928702048228492390
def w258 : Nat := 6144129543616877892
def w259 : Nat := 11574427654344912815
def w260 : Nat := 14355442857803810
def w261 : Nat := 9570295239278626
def w262 : Nat := 14355442855575552
def w263 : Nat := 6158484986391449712
def w264 : Nat := 12288259087318101903
def w265 : Nat := 9838263506012113546
def w266 : Nat := 6148914691404947295
def w267 : Nat := 1600085855
def w268 : Nat := 18446744072109465760
def w269 : Nat := 18441958921796059136
def w270 : Nat := 12297266423929547432
def w271 : Nat := 18445899635641872624
def w272 : Nat := 18374403900029324492
def w273 : Nat := 18441958925232032972
def w274 : Nat := 18445899634462730920
def w275 : Nat := 18446462593006217898
def w276 : Nat := 18070969245931993800
def w277 : Nat := 18085043205308416000
def w278 : Nat := 18441958926087684044
def w279 : Nat := 18446744073708437486
def w280 : Nat := 18374403896593350656
def w281 : Nat := 17216961131453612032
def w282 : Nat := 18445899631599550464
def w283 : Nat := 17216961135226446048
def w284 : Nat := 18432388630598185152
def w285 : Nat := 12297829382470806152
def w286 : Nat := 17216961135460019916
def w287 : Nat := 18374966859129744896
def w288 : Nat := 18441958926088994784
def w289 : Nat := 18085043208677017800
def w290 : Nat := 18446462594434531276
def w291 : Nat := 18085043209515891400
def w292 : Nat := 18445336677347557320
def w293 : Nat := 18374966857988876800
def w294 : Nat := 18422818335600213760
def w295 : Nat := 18441958925837332704
def w296 : Nat := 18446744072277764776
def w297 : Nat := 17216961135428562156
def w298 : Nat := 18441958926089781228
def w299 : Nat := 18441958926005762794
def w300 : Nat := 17361641479790960800
def w301 : Nat := 18085043208171727530
def w302 : Nat := 12288259084372672512
def w303 : Nat := 18446462594437808126
def w304 : Nat := 12297829381900372104
def w305 : Nat := 12297829382304604320
def w306 : Nat := 17361641477096079360

def s0_T : Nat := 6365935209750747224
def s0_R : LN := [0,1,2]
def s0_E : L3 := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : f6 s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List d5 := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, d6 true s0_R s0_T s := zNil
def s0_C : List (Nat × L3) := []
def s0_t : Tabs := (s0_C.map (pk0 true s0_Z),[],[[]],[3,4,6],[0,1,2,5,7])
def s0_PM : LN := [8,16,64]
def s0_QM : LN := [1,2,4,32,128]
def s0_C16 := p9 s0_t.cuts
def s0_K16 := p9 (s0_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : py0 true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := ry0 s0_B (mk0 s0_Z_ok (by decide)) (by decide +kernel)
def s0_P : LLN := [[0,1,2,3]]
def s0_d_1 : LLN := [[w0,w1],[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : r5 true s0_T 1 s0_d_1 := dy0 (nl := 0) (nx := []) (jx0 s0_P 0 []) s0_cfg (r6 true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := p9 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : LLN := [[w4,w0,w3],[w5,w0,w3],[w0,w3,w6],[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : r5 true s0_T 2 s0_d_2 := dy0 (nl := 2) (nx := s0_x_1) (jx0 s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := p9 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : LLN := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : r5 true s0_T 3 s0_d_3 := dy0 (nl := 4) (nx := s0_x_2) (jx0 s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := r9 s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 6221254864074593878
def s1_R : LN := [0,1,2]
def s1_E : L3 := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : f6 s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List d5 := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, d6 true s1_R s1_T s := zNil
def s1_C : List (Nat × L3) := []
def s1_t : Tabs := (s1_C.map (pk0 true s1_Z),[],[[],[1]],[1,2,4],[0,3,5])
def s1_PM : LN := [2,4,16]
def s1_QM : LN := [1,8,32]
def s1_C16 := p9 s1_t.cuts
def s1_K16 := p9 (s1_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : py0 true s1_R s1_T s1_E s1_t 0 0 7 3 3 8 73 511 s1_PM s1_QM s1_C16 s1_K16 := ry0 s1_B (mk0 s1_Z_ok (by decide)) (by decide +kernel)
def s1_P : LLN := [[0,3,1,2,5]]
def s1_d_1 : LLN := [[w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : r5 true s1_T 1 s1_d_1 := dy0 (nl := 0) (nx := []) (jx0 s1_P 0 []) s1_cfg (r6 true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := p9 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : LLN := [[w0,w8,w6],[w0,w6],[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : r5 true s1_T 2 s1_d_2 := dy0 (nl := 1) (nx := s1_x_1) (jx0 s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := p9 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : LLN := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : r5 true s1_T 3 s1_d_3 := dy0 (nl := 3) (nx := s1_x_2) (jx0 s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := r9 s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 14033993530586874562
def s2_R : LN := [0,1,2]
def s2_E : L3 := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : f6 s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List d5 := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, d6 true s2_R s2_T s := zNil
def s2_C : List (Nat × L3) := []
def s2_t : Tabs := (s2_C.map (pk0 true s2_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
def s2_PM : LN := [2,64,128]
def s2_QM : LN := [1,4,8,16,32]
def s2_C16 := p9 s2_t.cuts
def s2_K16 := p9 (s2_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : py0 true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := ry0 s2_B (mk0 s2_Z_ok (by decide)) (by decide +kernel)
def s2_P : LLN := [[0,3,2,1]]
def s2_d_1 : LLN := [[w9,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : r5 true s2_T 1 s2_d_1 := dy0 (nl := 0) (nx := []) (jx0 s2_P 0 []) s2_cfg (r6 true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := p9 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : LLN := [[w8,w10,w3],[w11,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : r5 true s2_T 2 s2_d_2 := dy0 (nl := 1) (nx := s2_x_1) (jx0 s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := p9 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : LLN := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : r5 true s2_T 3 s2_d_3 := dy0 (nl := 2) (nx := s2_x_2) (jx0 s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := r9 s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 15625477333024561368
def s3_R : LN := [0,1,2]
def s3_E : L3 := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : f6 s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List d5 := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, d6 true s3_R s3_T s := zNil
def s3_C : List (Nat × L3) := []
def s3_t : Tabs := (s3_C.map (pk0 true s3_Z),[],[],[3,4,7],[1,2,5])
def s3_PM : LN := [8,16,128]
def s3_QM : LN := [2,4,32]
def s3_C16 := p9 s3_t.cuts
def s3_K16 := p9 (s3_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : py0 true s3_R s3_T s3_E s3_t 0 0 7 3 3 8 73 511 s3_PM s3_QM s3_C16 s3_K16 := ry0 s3_B (mk0 s3_Z_ok (by decide)) (by decide +kernel)
def s3_P : LLN := []
def s3_d_2 : LLN := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : r5 true s3_T 2 s3_d_2 := dy0 (nl := 0) (nx := []) (jx0 s3_P 0 []) s3_cfg (r6 true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := r9 s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 18307411834196524560
def s4_R : LN := [0,1,2,3]
def s4_E : L3 := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : f6 s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List d5 := [(6148914691236517205,3,[1,3,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_Z_ok : ∀ s ∈ s4_Z, d6 true s4_R s4_T s := rk0 (yq0 (w := 0) s4_B s3_B s3_L (by decide +kernel)) zNil
def s4_C : List (Nat × L3) := [(0,[])]
def s4_t : Tabs := (s4_C.map (pk0 true s4_Z),[],[],[4,9,10,12],[0,5,6,8])
def s4_PM : LN := [16,512,1024,4096]
def s4_QM : LN := [1,32,64,256]
def s4_C16 := p9 s4_t.cuts
def s4_K16 := p9 (s4_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : py0 true s4_R s4_T s4_E s4_t 1 1 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := ry0 s4_B (mk0 s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_P : LLN := [[0]]
def s4_d_3 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : r5 true s4_T 3 s4_d_3 := dy0 (nl := 0) (nx := []) (jx0 s4_P 1 [0]) s4_cfg (r6 true s4_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := r9 s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 17172487410526776912
def s5_R : LN := [0,1,2,3]
def s5_E : L3 := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : f6 s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List d5 := [(3689348814741910323,4,[2,0,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_Z_ok : ∀ s ∈ s5_Z, d6 true s5_R s5_T s := rk0 (yq0 (w := 0) s5_B s2_B s2_L (by decide +kernel)) zNil
def s5_C : List (Nat × L3) := [(0,[])]
def s5_t : Tabs := (s5_C.map (pk0 true s5_Z),[],[],[4,6,9,10,13,14],[0,2,5,7,8,12])
def s5_PM : LN := [16,64,512,1024,8192,16384]
def s5_QM : LN := [1,4,32,128,256,4096]
def s5_C16 := p9 s5_t.cuts
def s5_K16 := p9 (s5_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : py0 true s5_R s5_T s5_E s5_t 1 1 63 6 6 64 1090785345 68719476735 s5_PM s5_QM s5_C16 s5_K16 := ry0 s5_B (mk0 s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_P : LLN := [[0]]
def s5_d_4 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : r5 true s5_T 4 s5_d_4 := dy0 (nl := 0) (nx := []) (jx0 s5_P 2 [1504]) s5_cfg (r6 true s5_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := r9 s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 8391460049216894068
def s6_R : LN := [0,1,2]
def s6_E : L3 := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : f6 s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List d5 := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, d6 true s6_R s6_T s := zNil
def s6_C : List (Nat × L3) := []
def s6_t : Tabs := (s6_C.map (pk0 true s6_Z),[],[],[2,4,5,6],[0,7])
def s6_PM : LN := [4,16,32,64]
def s6_QM : LN := [1,128]
def s6_C16 := p9 s6_t.cuts
def s6_K16 := p9 (s6_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : py0 true s6_R s6_T s6_E s6_t 0 0 3 4 2 4 85 255 s6_PM s6_QM s6_C16 s6_K16 := ry0 s6_B (mk0 s6_Z_ok (by decide)) (by decide +kernel)
def s6_P : LLN := []
def s6_d_2 : LLN := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : r5 true s6_T 2 s6_d_2 := dy0 (nl := 0) (nx := []) (jx0 s6_P 0 []) s6_cfg (r6 true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := r9 s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 17460159226248622670
def s7_R : LN := [0,1,2,3]
def s7_E : L3 := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : f6 s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List d5 := [(6148914691236517205,3,[3,2,1],false),(71777214294589695,3,[2,0,1],false),(14757395258967641292,4,[2,0,3],true),(3689348814741910323,3,[2,3,0],false),(12297829382473034410,4,[3,1,2],true),(1085102592571150095,3,[3,1,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_Z_ok : ∀ s ∈ s7_Z, d6 true s7_R s7_T s := rk0 (yq0 (w := 0) s7_B s3_B s3_L (by decide +kernel)) (rk0 (yq0 (w := 0) s7_B s6_B s6_L (by decide +kernel)) (rk0 (yq0 (w := 2) s7_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 0) s7_B s3_B s3_L (by decide +kernel)) (rk0 (yq0 (w := 1) s7_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 0) s7_B s6_B s6_L (by decide +kernel)) zNil)))))
def s7_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[]),(2,[(0,0,1)]),(3,[]),(4,[]),(5,[])]
def s7_t : Tabs := (s7_C.map (pk0 true s7_Z),[],[[],[0,2]],[1,2,3,6,9,12,13,14,15],[0,4,5,7,8,10,11])
def s7_PM : LN := [2,4,8,64,512,4096,8192,16384,32768]
def s7_QM : LN := [1,16,32,128,256,1024,2048]
def s7_C16 := p9 s7_t.cuts
def s7_K16 := p9 (s7_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : py0 true s7_R s7_T s7_E s7_t 7 7 127 9 7 128 72624976668147841 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := ry0 s7_B (mk0 s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_P : LLN := [[5,0,2,6,1,4,7,12,13,19,22,11,14,16,17,18],[10,3,20,21,27,24,29,8,9]]
def s7_d_3 : LLN := [[w13,w0,w8,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : r5 true s7_T 3 s7_d_3 := dy0 (nl := 0) (nx := []) (jx0 s7_P 0 []) s7_cfg (r6 true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := p9 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
def s7_d_4 : LLN := [[w0,w8,w3,w15,w12],[w16,w8,w3,w12],[w0,w8,w3,w17,w12],[w13,w0,w18,w8,w3],[w0,w8,w3,w14,w12],[w19,w0,w8,w20,w3],[w19,w13,w0,w8,w3],[w0,w8,w3,w21,w12],[w22,w8,w3,w12],[w0,w8,w3,w23,w12],[w24,w8,w3,w12],[w0,w8,w3,w12,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : r5 true s7_T 4 s7_d_4 := dy0 (nl := 1) (nx := s7_x_3) (jx0 s7_P 14 [390424905879012369]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := p9 s7_d_4
theorem s7_n_4 : 12 = s7_d_4.length := rfl
def s7_d_5 : LLN := [[w4,w0,w8,w3,w12],[w26,w0,w8,w3,w12],[w19,w0,w8,w3,w12],[w27,w0,w8,w3,w12],[w28,w0,w8,w3,w12],[w0,w8,w20,w3,w12],[w0,w8,w3,w12,w25],[w13,w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : r5 true s7_T 5 s7_d_5 := dy0 (nl := 12) (nx := s7_x_4) (jx0 s7_P 166 [144187279930359810,555370066573611536,117939115026123536,4981634449456440336,3538445168272765474,11191764074391146976,1152940200599687857,5922861000481247280,86486773755292595,86487873530176769,3712572149590008592,67]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := p9 s7_d_5
theorem s7_n_5 : 8 = s7_d_5.length := rfl
def s7_d_6 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : r5 true s7_T 6 s7_d_6 := dy0 (nl := 8) (nx := s7_x_5) (jx0 s7_P 24 [49639667310199302,11653190321326690891]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := r9 s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 3761688987579986996
def s8_R : LN := [0,1,2]
def s8_E : L3 := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : f6 s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List d5 := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, d6 true s8_R s8_T s := zNil
def s8_C : List (Nat × L3) := []
def s8_t : Tabs := (s8_C.map (pk0 true s8_Z),[],[[]],[2,4,5],[0,1,3,6,7])
def s8_PM : LN := [4,16,32]
def s8_QM : LN := [1,2,8,64,128]
def s8_C16 := p9 s8_t.cuts
def s8_K16 := p9 (s8_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : py0 true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := ry0 s8_B (mk0 s8_Z_ok (by decide)) (by decide +kernel)
def s8_P : LLN := [[0,1,2,3]]
def s8_d_1 : LLN := [[w8,w15],[w29,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : r5 true s8_T 1 s8_d_1 := dy0 (nl := 0) (nx := []) (jx0 s8_P 0 []) s8_cfg (r6 true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := p9 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : LLN := [[w4,w8,w3],[w30,w8,w3],[w8,w3,w31],[w11,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : r5 true s8_T 2 s8_d_2 := dy0 (nl := 2) (nx := s8_x_1) (jx0 s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := p9 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : LLN := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : r5 true s8_T 3 s8_d_3 := dy0 (nl := 4) (nx := s8_x_2) (jx0 s8_P 4 [12816]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := r9 s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 6152573921769182562
def s9_R : LN := [0,1,2,3]
def s9_E : L3 := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : f6 s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List d5 := [(1085102592571150095,4,[1,0,3],false),(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[1,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_Z_ok : ∀ s ∈ s9_Z, d6 true s9_R s9_T s := rk0 (yq0 (w := 0) s9_B s8_B s8_L (by decide +kernel)) (rk0 (yq0 (w := 4) s9_B s1_B s1_L (by decide +kernel)) (rk0 (yq0 (w := 0) s9_B s0_B s0_L (by decide +kernel)) zNil))
def s9_C : List (Nat × L3) := [(0,[(0,0,1),(1,3,2)]),(1,[]),(0,[]),(2,[]),(0,[(0,0,1)]),(0,[(3,0,1)])]
def s9_t : Tabs := (s9_C.map (pk0 true s9_Z),[],[[]],[1,6,8,10,12],[0,2,3,4,7,9,11])
def s9_PM : LN := [2,64,256,1024,4096]
def s9_QM : LN := [1,4,8,16,128,512,2048]
def s9_C16 := p9 s9_t.cuts
def s9_K16 := p9 (s9_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : py0 true s9_R s9_T s9_E s9_t 6 6 127 5 7 128 270549121 34359738367 s9_PM s9_QM s9_C16 s9_K16 := ry0 s9_B (mk0 s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_P : LLN := [[1,3,2,6,0,4,5,7,8,9]]
def s9_d_3 : LLN := [[w0,w8,w3,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : r5 true s9_T 3 s9_d_3 := dy0 (nl := 0) (nx := []) (jx0 s9_P 1 [4]) s9_cfg (r6 true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := p9 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := rfl
def s9_d_4 : LLN := [[w4,w0,w8,w3,w12],[w0,w8,w10,w3,w12],[w5,w0,w8,w3,w12],[w30,w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : r5 true s9_T 4 s9_d_4 := dy0 (nl := 1) (nx := s9_x_3) (jx0 s9_P 12 [2619932480288]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := p9 s9_d_4
theorem s9_n_4 : 4 = s9_d_4.length := rfl
def s9_d_5 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : r5 true s9_T 5 s9_d_5 := dy0 (nl := 4) (nx := s9_x_4) (jx0 s9_P 19 [2162292837555673203,35521505]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := r9 s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 15866986548180474930
def s10_R : LN := [0,1,2,3]
def s10_E : L3 := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : f6 s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List d5 := [(17361641481138401520,4,[3,0,1],true),(1085102592571150095,4,[0,1,3],false),(6148914691236517205,3,[1,3,2],false),(3689348814741910323,3,[3,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ s ∈ s10_Z, d6 true s10_R s10_T s := rk0 (yq0 (w := 4) s10_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 0) s10_B s2_B s2_L (by decide +kernel)) (rk0 (yq0 (w := 0) s10_B s3_B s3_L (by decide +kernel)) (rk0 (yq0 (w := 0) s10_B s6_B s6_L (by decide +kernel)) zNil)))
def s10_C : List (Nat × L3) := [(0,[(1,1,2),(0,3,0)]),(1,[(1,0,1),(2,3,2)]),(2,[]),(0,[(1,1,2)]),(1,[(1,0,1)]),(0,[]),(1,[]),(3,[]),(1,[(1,0,2)]),(0,[(2,0,1)])]
def s10_t : Tabs := (s10_C.map (pk0 true s10_Z),[],[[]],[1,4,5,10,11,12,14],[0,3,6,8,9,13])
def s10_PM : LN := [2,16,32,1024,2048,4096,16384]
def s10_QM : LN := [1,8,64,256,512,8192]
def s10_C16 := p9 s10_t.cuts
def s10_K16 := p9 (s10_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : py0 true s10_R s10_T s10_E s10_t 10 10 63 7 6 64 69810262081 4398046511103 s10_PM s10_QM s10_C16 s10_K16 := ry0 s10_B (mk0 s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_P : LLN := [[2,6,7,5,0,1,3,4,10,11,12,13,8,9,14,15],[16]]
def s10_d_3 : LLN := [[w0,w8,w33,w3],[w34,w0,w8,w3],[w8,w33,w10,w3],[w34,w8,w10,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : r5 true s10_T 3 s10_d_3 := dy0 (nl := 0) (nx := []) (jx0 s10_P 4 [21588]) s10_cfg (r6 true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := p9 s10_d_3
theorem s10_n_3 : 4 = s10_d_3.length := rfl
def s10_d_4 : LLN := [[w0,w8,w10,w3,w12],[w8,w10,w3,w12],[w5,w8,w3,w12],[w0,w8,w3,w12,w35],[w36,w0,w8,w3,w12],[w0,w8,w3,w12,w37],[w38,w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : r5 true s10_T 4 s10_d_4 := dy0 (nl := 4) (nx := s10_x_3) (jx0 s10_P 23 [839747745265825632,185138806816]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := p9 s10_d_4
theorem s10_n_4 : 7 = s10_d_4.length := rfl
def s10_d_5 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : r5 true s10_T 5 s10_d_5 := dy0 (nl := 7) (nx := s10_x_4) (jx0 s10_P 28 [49558300754839936,16238613228624745019,1]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := r9 s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 1517736233240892688
def s11_R : LN := [0,1,2,3]
def s11_E : L3 := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : f6 s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List d5 := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, d6 true s11_R s11_T s := zNil
def s11_C : List (Nat × L3) := []
def s11_t : Tabs := (s11_C.map (pk0 true s11_Z),[],[],[4,8,10],[0,2,5,6,9,14])
def s11_PM : LN := [16,256,1024]
def s11_QM : LN := [1,4,32,64,512,16384]
def s11_C16 := p9 s11_t.cuts
def s11_K16 := p9 (s11_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : py0 true s11_R s11_T s11_E s11_t 0 0 63 3 6 64 4161 262143 s11_PM s11_QM s11_C16 s11_K16 := ry0 s11_B (mk0 s11_Z_ok (by decide)) (by decide +kernel)
def s11_P : LLN := []
def s11_d_3 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : r5 true s11_T 3 s11_d_3 := dy0 (nl := 0) (nx := []) (jx0 s11_P 0 []) s11_cfg (r6 true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := r9 s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 18423681082872172628
def s12_R : LN := [0,1,2,3,4]
def s12_E : L3 := [(0,2,3),(1,0,2),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : f6 s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List d5 := [(4919131752989213764,4,[4,2,3],true),(13889313184910721216,4,[4,0,3],true),(14355442858917939,4,[2,0,4],false),(1085102592571150095,4,[0,3,1,4],false),(361700864190383365,3,[3,4,1],false),(3689348814741910323,5,[0,3,2,4],false),(6148914691236517205,7,[1,2,3,4],false),(17361641481138401520,6,[4,3,1,0],true),(3472328296227680304,4,[3,4,0],true),(57421771435671756,4,[4,2,0],true),(71777214294589695,6,[2,0,1,4],false),(281470681808895,4,[0,3,1,2],false),(4222189076152335,3,[0,4,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_Z_ok : ∀ s ∈ s12_Z, d6 true s12_R s12_T s := rk0 (yq0 (w := 2) s12_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 6) s12_B s1_B s1_L (by decide +kernel)) (rk0 (yq0 (w := 0) s12_B s2_B s2_L (by decide +kernel)) (rk0 (yq0 (w := 0) s12_B s4_B s4_L (by decide +kernel)) (rk0 (yq0 (w := 0) s12_B s3_B s3_L (by decide +kernel)) (rk0 (yq0 (w := 0) s12_B s5_B s5_L (by decide +kernel)) (rk0 (yq0 (w := 0) s12_B s7_B s7_L (by decide +kernel)) (rk0 (yq0 (w := 4) s12_B s9_B s9_L (by decide +kernel)) (rk0 (yq0 (w := 4) s12_B s8_B s8_L (by decide +kernel)) (rk0 (yq0 (w := 2) s12_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 0) s12_B s10_B s10_L (by decide +kernel)) (rk0 (yq0 (w := 0) s12_B s11_B s11_L (by decide +kernel)) (rk0 (yq0 (w := 0) s12_B s3_B s3_L (by decide +kernel)) zNil))))))))))))
set_option maxRecDepth 16384 in
def s12_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(2,2,3)]),(6,[]),(6,[(0,0,1),(2,1,3)]),(7,[]),(8,[]),(5,[]),(6,[(3,0,1),(0,1,3)]),(9,[(0,0,1)]),(9,[]),(10,[]),(6,[(2,0,2),(3,2,3)]),(6,[(1,0,3),(0,0,3)]),(6,[(2,0,3),(3,4,1)]),(6,[(2,1,2),(3,4,0)]),(6,[(0,1,3),(1,4,2)]),(6,[(2,1,2),(3,4,3)]),(7,[(2,0,1)]),(6,[(2,1,2),(1,4,3)]),(10,[(1,0,3)]),(7,[(0,0,1)]),(9,[(2,0,1)]),(10,[(3,0,3)]),(11,[]),(12,[]),(6,[(0,1,3),(3,4,0)]),(7,[(1,0,1)]),(6,[(2,1,3),(1,4,2)]),(8,[(3,0,1)]),(6,[(1,2,3),(3,2,3)]),(6,[(0,0,1)]),(6,[(3,0,1)]),(6,[(1,0,2)]),(6,[(2,0,2)]),(6,[(0,0,3)]),(6,[(2,0,3)]),(6,[(2,1,2)]),(6,[(0,1,3)]),(6,[(2,1,3)]),(6,[(1,2,3)]),(6,[(3,2,3)])]
def s12_t : Tabs := (s12_C.map (pk0 true s12_Z),[],[[]],[2,4,6,12,17,18,19,21,23,24,26,27,28,29,30],[0,1,3,5,8,10,13,14,16,20,22])
def s12_PM : LN := [4,16,64,4096,131072,262144,524288,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824]
def s12_QM : LN := [1,2,8,32,256,1024,8192,16384,65536,1048576,4194304]
def s12_C16 := p9 s12_t.cuts
def s12_K16 := p9 (s12_t.kws.map cz0)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : py0 true s12_R s12_T s12_E s12_t 45 45 2047 15 11 2048 (ofL [36046397799139329,1126449931223104,17188261890]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s12_PM s12_QM s12_C16 s12_K16 := ry0 s12_B (mk0 s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_P : LLN := [[1,10,2,8,14,3,13,9,6,4,0,34,28,43,5,40],[7,21,27,18,35,11,15,19,20,22,30,41,42,44,12,38],[17,33,45,16,51,36,37,39,46,47,48,52,49,50,23,26],[29,31,57,68,77,24,60,53,54,55,56,63,70,72,73,25],[32,58,59,61,62,64,65,66,67,69,71,74,75,76,78,79]]
def s12_d_4 : LLN := [[w39,w0,w40,w12,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : r5 true s12_T 4 s12_d_4 := dy0 (nl := 0) (nx := []) (jx0 s12_P 0 []) s12_cfg (r6 true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := p9 s12_d_4
theorem s12_n_4 : 1 = s12_d_4.length := rfl
def s12_d_5 : LLN := [[w39,w0,w3,w12,w41],[w0,w42,w3,w12,w41,w43],[w0,w42,w3,w12,w44,w41],[w0,w45,w3,w12,w41,w43],[w0,w45,w3,w12,w44,w41],[w46,w0,w45,w12,w41],[w46,w47,w0,w12,w41],[w0,w8,w3,w48,w41,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : r5 true s12_T 5 s12_d_5 := dy0 (nl := 1) (nx := s12_x_4) (jx0 s12_P 36 [6422138715069989034,268408075589073723,590888894553]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := p9 s12_d_5
theorem s12_n_5 : 8 = s12_d_5.length := rfl
def s12_d_6 : LLN := [[w46,w0,w50,w8,w12,w41],[w51,w0,w8,w52,w12,w41],[w19,w53,w0,w8,w3,w41],[w0,w54,w3,w12,w41,w55],[w56,w0,w8,w3,w41],[w0,w8,w57,w12,w41],[w58,w59,w0,w3,w12,w41],[w0,w60,w8,w12,w41],[w13,w0,w42,w3,w12,w41],[w0,w42,w3,w12,w41],[w13,w0,w45,w3,w12,w41],[w0,w45,w3,w12,w41],[w61,w0,w8,w3,w12,w41],[w13,w0,w8,w3,w12,w41,w43],[w0,w8,w3,w12,w41,w43],[w62,w0,w8,w3,w12,w41],[w13,w0,w8,w3,w12,w44,w41],[w0,w8,w3,w12,w44,w41],[w46,w13,w0,w8,w12,w41],[w0,w52,w3,w63,w12,w41],[w0,w3,w63,w12,w41],[w47,w0,w52,w3,w12,w41],[w47,w0,w3,w12,w41],[w46,w0,w8,w52,w12,w41],[w0,w8,w3,w12,w64,w41],[w0,w8,w52,w3,w12,w41,w49],[w0,w8,w3,w12,w48,w41],[w46,w0,w8,w3,w12,w41,w49],[w46,w53,w0,w8,w3,w12,w41],[w0,w8,w65,w3,w12,w41,w49],[w0,w8,w65,w3,w12,w41],[w62,w0,w8,w3,w12,w41,w49],[w53,w0,w8,w3,w41,w49],[w53,w0,w8,w66,w3,w12,w41],[w0,w8,w66,w3,w12,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : r5 true s12_T 6 s12_d_6 := dy0 (nl := 8) (nx := s12_x_5) (jx0 s12_P 762 [3691544335429426011,266750536275658160,504686218941250334,4355006197454780160,2748394661820379964,13524982866155125682,13846537781725259307,6994133927163142408,2460761861642152478,2314888597658542080,14044212748109406240,1662143118535148069,2170743206102045230,31525885091412993,11736559712599019810,16574088862857849446,6756806962272950689,5773617060518072556,16889178524464751328,2306438953108119553,146566597939962336,13074665626487037986,1231929203752967720,10025620466132518663,2318640255620342046,6129768530125887518,4340512750990744757,16952496455930463595,3770921370751252542,9626537886207524148,16957940823877484625,4852042687317629337,4682298548631629237,12489401871858139393,4923935040653707189,4276505694020065620,2204429920156597077,6991563103625304730,11736560812802729243,16574088862857849446,11049398709258291089,1177409837541268597,15142745747300947409,8102506225039122981,3711863318363900359,1989557173245008281,14108854916876120885,5890624008118865939,15480229142967334837,12806105944313411254,6139872306194895089,6004217551967755021,10775294860718199763,14642701863671044501,947550003058197301,7818781646852412221,6384021158035202622,7725176071229905241,118014615958581]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := p9 s12_d_6
theorem s12_n_6 : 35 = s12_d_6.length := rfl
def s12_d_7_0 : LLN := [[w0,w50,w8,w3,w12,w41],[w51,w0,w8,w3,w12,w41],[w0,w8,w3,w12,w37,w41],[w19,w0,w8,w3,w12,w41],[w0,w54,w8,w3,w12,w41],[w0,w8,w3,w12,w41,w55],[w58,w0,w8,w3,w12,w41],[w59,w0,w8,w3,w12,w41],[w13,w0,w8,w3,w12,w41],[w0,w8,w52,w3,w12,w41],[w46,w0,w8,w3,w12,w41],[w0,w8,w3,w12,w41,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_0 : r5 true s12_T 7 s12_d_7_0 := dy0 (nl := 35) (nx := s12_x_6) (jx0 s12_P 795 [12890249961964353547,4688565250950052064,1301843632983179537,11171180946802467662,2307817882721157120,11173430774290907140,3668659147272467171,16357356588872314417,150349564562125665,2613403094728180242,2387490452437213224,16438719324551716416,4702916909654549025,1252424017546191390,4703749308423619713,509212496768360721,2214720208965977863,1252304454016070369,1738040790837829185,506392263952269644,16221486617364407495,1243293806660497715,506406613976645136,11973433180070875618,576469593705989670,13912288860387213338,14883126869098783,6936106652095636016,16249288498805084624,1234339436302635828,506392298298282305,14748385127860153543,8206293467587811089,16176930550859047024,27094221366428468,7107490144038543682,1302120903469589098,7070090664742031361,923258277003283298,5900634691208347869,1117169601729662845,4921077821692227625,2181481861332878411,2180587704952226306,12325394140621704199,12736402606736477272,105758384744087754,941182990527996144,15206130393617804848,3754732557277283640,13236555459868200334,2162141628827027845,13645642005755777815,3586837553899320347,2025312633726114862,512908718700698715,10174477022056089351,13124350348279001827,12880209995709461090,16336858411650167874,2747728358877637504,12758449531220156710,17580665293397238015,11332355453125115169,1092]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_1 : LLN := [[w53,w0,w8,w3,w12,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_1 : r5 true s12_T 7 s12_d_7_1 := dy0 (nl := 35) (nx := s12_x_6) (jx0 s12_P 75 [1336358285212829883,3941612285559178758,3198151987829011231,3183124836104481830,2863078576096554052,2181473009529669158,4944183036365204347,4]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7 : LLN := (s12_d_7_0 ++ s12_d_7_1)
theorem s12_l_7 : r5 true s12_T 7 s12_d_7 := (r7 s12_l_7_0 s12_l_7_1)
def s12_x_7 := p9 s12_d_7
theorem s12_n_7 : 13 = s12_d_7.length := rfl
def s12_d_8 : LLN := [[w0,w8,w3,w12,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8 : r5 true s12_T 8 s12_d_8 := dy0 (nl := 13) (nx := s12_x_7) (jx0 s12_P 26 [18225027292910866408,15941849056469504468,538210221779]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 9 := r9 s12_B s12_l_8 (by decide +kernel)

def s13_T : Nat := 1736164148113840152
def s13_R : LN := [0,1,2]
def s13_E : L3 := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : f6 s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List d5 := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, d6 true s13_R s13_T s := zNil
def s13_C : List (Nat × L3) := []
def s13_t : Tabs := (s13_C.map (pk0 true s13_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
def s13_PM : LN := [8,16]
def s13_QM : LN := [1,2,4,32,64,128]
def s13_C16 := p9 s13_t.cuts
def s13_K16 := p9 (s13_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : py0 true s13_R s13_T s13_E s13_t 0 0 63 2 6 64 65 4095 s13_PM s13_QM s13_C16 s13_K16 := ry0 s13_B (mk0 s13_Z_ok (by decide)) (by decide +kernel)
def s13_P : LLN := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s13_d_2 : LLN := [[w4,w10,w3],[w0,w8,w1],[w0,w67,w8],[w0,w68,w3],[w69,w8,w3],[w2,w8,w3],[w70,w0,w3],[w11,w71,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : r5 true s13_T 2 s13_d_2 := dy0 (nl := 0) (nx := []) (jx0 s13_P 0 []) s13_cfg (r6 true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := p9 s13_d_2
theorem s13_n_2 : 8 = s13_d_2.length := rfl
def s13_d_3 : LLN := [[w4,w0,w8,w3],[w0,w8,w10,w3],[w5,w0,w8,w3],[w26,w0,w8,w3],[w0,w8,w3,w31],[w11,w0,w8,w3],[w51,w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : r5 true s13_T 3 s13_d_3 := dy0 (nl := 8) (nx := s13_x_2) (jx0 s13_P 10 [581519483136]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := p9 s13_d_3
theorem s13_n_3 : 7 = s13_d_3.length := rfl
def s13_d_4 : LLN := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : r5 true s13_T 4 s13_d_4 := dy0 (nl := 7) (nx := s13_x_3) (jx0 s13_P 12 [451118976617130256]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := r9 s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 3829244012798424356
def s14_R : LN := [0,1,2,3]
def s14_E : L3 := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : f6 s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List d5 := [(71777214294589695,5,[0,2,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_Z_ok : ∀ s ∈ s14_Z, d6 true s14_R s14_T s := rk0 (yq0 (w := 0) s14_B s13_B s13_L (by decide +kernel)) zNil
def s14_C : List (Nat × L3) := [(0,[])]
def s14_t : Tabs := (s14_C.map (pk0 true s14_Z),[],[],[2,5,8,12,13],[0,3,4,6,9,15])
def s14_PM : LN := [4,32,256,4096,8192]
def s14_QM : LN := [1,8,16,64,512,32768]
def s14_C16 := p9 s14_t.cuts
def s14_K16 := p9 (s14_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : py0 true s14_R s14_T s14_E s14_t 1 1 63 5 6 64 17043521 1073741823 s14_PM s14_QM s14_C16 s14_K16 := ry0 s14_B (mk0 s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_P : LLN := [[0]]
def s14_d_5 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : r5 true s14_T 5 s14_d_5 := dy0 (nl := 0) (nx := []) (jx0 s14_P 2 [45024]) s14_cfg (r6 true s14_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := r9 s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 17655505840838604036
def s15_R : LN := [0,1,2,3]
def s15_E : L3 := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : f6 s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List d5 := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, d6 true s15_R s15_T s := zNil
def s15_C : List (Nat × L3) := []
def s15_t : Tabs := (s15_C.map (pk0 true s15_Z),[],[],[2,8,13],[0,3,6,7,9])
def s15_PM : LN := [4,256,8192]
def s15_QM : LN := [1,8,64,128,512]
def s15_C16 := p9 s15_t.cuts
def s15_K16 := p9 (s15_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : py0 true s15_R s15_T s15_E s15_t 0 0 31 3 5 32 1057 32767 s15_PM s15_QM s15_C16 s15_K16 := ry0 s15_B (mk0 s15_Z_ok (by decide)) (by decide +kernel)
def s15_P : LLN := []
def s15_d_3 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : r5 true s15_T 3 s15_d_3 := dy0 (nl := 0) (nx := []) (jx0 s15_P 0 []) s15_cfg (r6 true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := r9 s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 6172277470791226792
def s16_R : LN := [0,1,2,3]
def s16_E : L3 := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : f6 s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List d5 := [(3689348814741910323,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, d6 true s16_R s16_T s := rk0 (yq0 (w := 0) s16_B s0_B s0_L (by decide +kernel)) zNil
def s16_C : List (Nat × L3) := [(0,[])]
def s16_t : Tabs := (s16_C.map (pk0 true s16_Z),[],[],[3,5,10,12],[1,2,13])
def s16_PM : LN := [8,32,1024,4096]
def s16_QM : LN := [2,4,8192]
def s16_C16 := p9 s16_t.cuts
def s16_K16 := p9 (s16_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : py0 true s16_R s16_T s16_E s16_t 1 1 7 4 3 8 585 4095 s16_PM s16_QM s16_C16 s16_K16 := ry0 s16_B (mk0 s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_P : LLN := [[0]]
def s16_d_4 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : r5 true s16_T 4 s16_d_4 := dy0 (nl := 0) (nx := []) (jx0 s16_P 2 [2784]) s16_cfg (r6 true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := r9 s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 6149759129051747672
def s17_R : LN := [0,1,2,3]
def s17_E : L3 := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : f6 s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List d5 := [(14757395258967641292,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_Z_ok : ∀ s ∈ s17_Z, d6 true s17_R s17_T s := rk0 (yq0 (w := 2) s17_B s1_B s1_L (by decide +kernel)) zNil
def s17_C : List (Nat × L3) := [(0,[])]
def s17_t : Tabs := (s17_C.map (pk0 true s17_Z),[],[],[3,4,6,8,10],[0,1,2,5,7,11])
def s17_PM : LN := [8,16,64,256,1024]
def s17_QM : LN := [1,2,4,32,128,2048]
def s17_C16 := p9 s17_t.cuts
def s17_K16 := p9 (s17_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : py0 true s17_R s17_T s17_E s17_t 1 1 63 5 6 64 17043521 1073741823 s17_PM s17_QM s17_C16 s17_K16 := ry0 s17_B (mk0 s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_P : LLN := [[0]]
def s17_d_4 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : r5 true s17_T 4 s17_d_4 := dy0 (nl := 0) (nx := []) (jx0 s17_P 2 [2272]) s17_cfg (r6 true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := r9 s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 17583447147272270852
def s18_R : LN := [0,1,2,3]
def s18_E : L3 := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : f6 s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List d5 := [(6148914691236517205,3,[2,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_Z_ok : ∀ s ∈ s18_Z, d6 true s18_R s18_T s := rk0 (yq0 (w := 0) s18_B s3_B s3_L (by decide +kernel)) zNil
def s18_C : List (Nat × L3) := [(0,[])]
def s18_t : Tabs := (s18_C.map (pk0 true s18_Z),[],[],[2,10,12,14],[0,3,6,8,9])
def s18_PM : LN := [4,1024,4096,16384]
def s18_QM : LN := [1,8,64,256,512]
def s18_C16 := p9 s18_t.cuts
def s18_K16 := p9 (s18_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : py0 true s18_R s18_T s18_E s18_t 1 1 31 4 5 32 33825 1048575 s18_PM s18_QM s18_C16 s18_K16 := ry0 s18_B (mk0 s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_P : LLN := [[0]]
def s18_d_3 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : r5 true s18_T 3 s18_d_3 := dy0 (nl := 0) (nx := []) (jx0 s18_P 1 [0]) s18_cfg (r6 true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := r9 s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 17285079119224172512
def s19_R : LN := [0,1,2,3]
def s19_E : L3 := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : f6 s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List d5 := [(6148914691236517205,3,[2,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_Z_ok : ∀ s ∈ s19_Z, d6 true s19_R s19_T s := rk0 (yq0 (w := 0) s19_B s3_B s3_L (by decide +kernel)) zNil
def s19_C : List (Nat × L3) := [(0,[])]
def s19_t : Tabs := (s19_C.map (pk0 true s19_Z),[],[],[5,6,8,9],[0,1,3,4])
def s19_PM : LN := [32,64,256,512]
def s19_QM : LN := [1,2,8,16]
def s19_C16 := p9 s19_t.cuts
def s19_K16 := p9 (s19_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : py0 true s19_R s19_T s19_E s19_t 1 1 15 4 4 16 4369 65535 s19_PM s19_QM s19_C16 s19_K16 := ry0 s19_B (mk0 s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_P : LLN := [[0]]
def s19_d_3 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : r5 true s19_T 3 s19_d_3 := dy0 (nl := 0) (nx := []) (jx0 s19_P 1 [0]) s19_cfg (r6 true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := r9 s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 18068717411758045888
def s20_R : LN := [0,1,2,3]
def s20_E : L3 := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : f6 s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List d5 := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, d6 true s20_R s20_T s := zNil
def s20_C : List (Nat × L3) := []
def s20_t : Tabs := (s20_C.map (pk0 true s20_Z),[],[],[6,7,11,12],[2,3,4,5,8])
def s20_PM : LN := [64,128,2048,4096]
def s20_QM : LN := [4,8,16,32,256]
def s20_C16 := p9 s20_t.cuts
def s20_K16 := p9 (s20_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : py0 true s20_R s20_T s20_E s20_t 0 0 31 4 5 32 33825 1048575 s20_PM s20_QM s20_C16 s20_K16 := ry0 s20_B (mk0 s20_Z_ok (by decide)) (by decide +kernel)
def s20_P : LLN := []
def s20_d_3 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : r5 true s20_T 3 s20_d_3 := dy0 (nl := 0) (nx := []) (jx0 s20_P 0 []) s20_cfg (r6 true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := r9 s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 18163294447063858192
def s21_R : LN := [0,1,2,3]
def s21_E : L3 := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : f6 s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List d5 := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, d6 true s21_R s21_T s := zNil
def s21_C : List (Nat × L3) := []
def s21_t : Tabs := (s21_C.map (pk0 true s21_Z),[],[],[4,10,12,13,14],[0,5,6,8,9])
def s21_PM : LN := [16,1024,4096,8192,16384]
def s21_QM : LN := [1,32,64,256,512]
def s21_C16 := p9 s21_t.cuts
def s21_K16 := p9 (s21_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : py0 true s21_R s21_T s21_E s21_t 0 0 31 5 5 32 1082401 33554431 s21_PM s21_QM s21_C16 s21_K16 := ry0 s21_B (mk0 s21_Z_ok (by decide)) (by decide +kernel)
def s21_P : LLN := []
def s21_d_3 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : r5 true s21_T 3 s21_d_3 := dy0 (nl := 0) (nx := []) (jx0 s21_P 0 []) s21_cfg (r6 true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := r9 s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 18229714776282166528
def s22_R : LN := [0,1,2,3,4]
def s22_E : L3 := [(0,8,9),(1,16,18),(2,9,13),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s22_B : f6 s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List d5 := [(1085102592571150095,4,[0,3,4,1],false),(6148914691236517205,4,[1,2,4,3],false),(18374966859414961920,4,[2,1,4,0],true),(12297829382473034410,4,[1,3,2,4],false),(3689348814741910323,4,[0,4,3,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_Z_ok : ∀ s ∈ s22_Z, d6 true s22_R s22_T s := rk0 (yq0 (w := 0) s22_B s18_B s18_L (by decide +kernel)) (rk0 (yq0 (w := 0) s22_B s19_B s19_L (by decide +kernel)) (rk0 (yq0 (w := 8) s22_B s11_B s11_L (by decide +kernel)) (rk0 (yq0 (w := 1) s22_B s20_B s20_L (by decide +kernel)) (rk0 (yq0 (w := 0) s22_B s21_B s21_L (by decide +kernel)) zNil))))
def s22_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s22_t : Tabs := (s22_C.map (pk0 true s22_Z),[],[[]],[8,10,13,15,18,20,21,26,27,28],[0,2,5,9,11,16,24,25])
def s22_PM : LN := [256,1024,8192,32768,262144,1048576,2097152,67108864,134217728,268435456]
def s22_QM : LN := [1,4,32,512,2048,65536,16777216,33554432]
def s22_C16 := p9 s22_t.cuts
def s22_K16 := p9 (s22_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : py0 true s22_R s22_T s22_E s22_t 5 5 255 10 8 256 (ofL [72340172838076673,4112]) (ofL [1152921504606846975,1048575]) s22_PM s22_QM s22_C16 s22_K16 := ry0 s22_B (mk0 s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_P : LLN := [[0,1,2,3,4,5,6]]
def s22_d_4 : LLN := [[w59,w0,w3,w12,w41],[w72,w0,w8,w3,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : r5 true s22_T 4 s22_d_4 := dy0 (nl := 0) (nx := []) (jx0 s22_P 0 []) s22_cfg (r6 true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := p9 s22_d_4
theorem s22_n_4 : 2 = s22_d_4.length := rfl
def s22_d_5 : LLN := [[w0,w8,w3,w12,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : r5 true s22_T 5 s22_d_5 := dy0 (nl := 2) (nx := s22_x_4) (jx0 s22_P 12 [108112918028544]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := r9 s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 5017086539555947936
def s23_R : LN := [0,1,2,3]
def s23_E : L3 := [(0,4,5),(1,12,14),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : f6 s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List d5 := [(3689348814741910323,5,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ s ∈ s23_Z, d6 true s23_R s23_T s := rk0 (yq0 (w := 0) s23_B s13_B s13_L (by decide +kernel)) zNil
def s23_C : List (Nat × L3) := [(0,[])]
def s23_t : Tabs := (s23_C.map (pk0 true s23_Z),[],[],[5,7,8,14],[0,1,3,4,6,9,12,13,15])
def s23_PM : LN := [32,128,256,16384]
def s23_QM : LN := [1,2,8,16,64,512,4096,8192,32768]
def s23_C16 := p9 s23_t.cuts
def s23_K16 := p9 (s23_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : py0 true s23_R s23_T s23_E s23_t 1 1 511 4 9 512 134480385 68719476735 s23_PM s23_QM s23_C16 s23_K16 := ry0 s23_B (mk0 s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_P : LLN := [[0]]
def s23_d_5 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : r5 true s23_T 5 s23_d_5 := dy0 (nl := 0) (nx := []) (jx0 s23_P 2 [53216]) s23_cfg (r6 true s23_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := r9 s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 4331680093339203608
def s24_R : LN := [0,1,2,3,4]
def s24_E : L3 := [(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : f6 s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List d5 := [(1095216660735,5,[0,1,2],false),(12297829382473034410,4,[2,3,1],false),(3689292520605548544,3,[2,3,0],true),(280375465148160,4,[1,0,2],false),(12297641735351828480,4,[2,3,1],false),(6124988953138320640,4,[1,4,2],false),(18446462603027742720,6,[3,1,0,2],true),(281470681808895,6,[1,3,0,2],false),(187647121205930,4,[2,3,1],false),(6148820867675914240,4,[3,1,2],true),(71777214294589695,6,[0,2,1,4],false),(4222189076152335,3,[0,1,4],false),(1085102592571150095,4,[3,0,4,1],false),(23925738098196565,3,[1,2,4],false),(71776119077928960,3,[1,2,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ s ∈ s24_Z, d6 true s24_R s24_T s := rk0 (yq0 (w := 0) s24_B s13_B s13_L (by decide +kernel)) (rk0 (yq0 (w := 1) s24_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 16) s24_B s6_B s6_L (by decide +kernel)) (rk0 (yq0 (w := 8) s24_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 17) s24_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 8) s24_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 16) s24_B s10_B s10_L (by decide +kernel)) (rk0 (yq0 (w := 0) s24_B s23_B s23_L (by decide +kernel)) (rk0 (yq0 (w := 1) s24_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 16) s24_B s2_B s2_L (by decide +kernel)) (rk0 (yq0 (w := 0) s24_B s14_B s14_L (by decide +kernel)) (rk0 (yq0 (w := 0) s24_B s3_B s3_L (by decide +kernel)) (rk0 (yq0 (w := 0) s24_B s21_B s21_L (by decide +kernel)) (rk0 (yq0 (w := 0) s24_B s6_B s6_L (by decide +kernel)) (rk0 (yq0 (w := 16) s24_B s3_B s3_L (by decide +kernel)) zNil))))))))))))))
set_option maxRecDepth 16384 in
def s24_C : List (Nat × L3) := [(0,[(2,0,1)]),(1,[(2,1,2)]),(0,[]),(2,[]),(0,[(0,0,1)]),(3,[]),(4,[(2,0,1),(1,3,2)]),(5,[(2,1,2)]),(6,[]),(0,[(2,0,2)]),(5,[(1,1,2)]),(4,[(1,1,2),(0,3,0)]),(0,[(0,1,2)]),(7,[]),(8,[]),(8,[(1,1,2)]),(9,[(2,0,1)]),(1,[(1,1,2)]),(10,[]),(10,[(1,0,2),(1,0,3)]),(0,[(0,0,2),(1,3,1)]),(6,[(1,0,1)]),(4,[(2,1,2)]),(9,[]),(0,[(3,0,1),(1,3,2)]),(5,[]),(11,[]),(0,[(0,0,2),(3,3,1)]),(10,[(3,1,3)]),(12,[]),(4,[]),(10,[(1,0,1),(0,4,2)]),(0,[(3,1,2),(2,1,2)]),(0,[(1,0,2),(2,3,1)]),(0,[(1,0,2),(0,3,1)]),(4,[(2,0,1)]),(13,[]),(6,[(1,1,3)]),(6,[(3,1,3)]),(4,[(1,1,2)]),(6,[(2,0,1)]),(5,[(0,0,1)]),(14,[]),(7,[(3,0,3)]),(9,[(1,0,1)]),(0,[(0,1,2),(1,3,0)]),(0,[(0,1,2),(3,3,0)]),(0,[(2,1,2)]),(10,[(1,1,3),(2,4,0)]),(6,[(1,0,1),(2,4,3)]),(0,[(1,1,2)]),(7,[(1,0,3)]),(0,[(3,1,2)]),(6,[(3,1,2)]),(10,[(1,0,2)]),(0,[(1,0,1)]),(10,[(3,0,2)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(10,[(1,0,1)]),(0,[(1,0,2)])]
def s24_t : Tabs := (s24_C.map (pk0 true s24_Z),[],[[]],[3,4,11,12,13,16,18,19,20,26,28,29],[0,1,2,5,6,7,8,9,10,14,15,17,21,22,23,24,25,30,31])
def s24_PM : LN := [8,16,2048,4096,8192,65536,262144,524288,1048576,67108864,268435456,536870912]
def s24_QM : LN := [1,2,4,32,64,128,256,512,1024,16384,32768,131072,2097152,4194304,8388608,16777216,33554432,1073741824,2147483648]
def s24_C16 := p9 s24_t.cuts
def s24_K16 := p9 (s24_t.kws.map cz0)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : py0 true s24_R s24_T s24_E s24_t 61 61 524287 12 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,536871936]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) s24_PM s24_QM s24_C16 s24_K16 := ry0 s24_B (mk0 s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_P : LLN := [[14,5,3,7,18,13,29,8,23,2,25,12,47,26,15,16],[38,22,37,21,30,17,9,50,0,28,10,52,51,1,43,46],[53,58,36,40,54,48,63,4,59,61,20,39,64,65,66,19],[76,101,56,62,70,73,74,82,84,146,67,69,75,77,33,85],[100,102,104,123,130,68,72,79,27,80,81,83,87,88,92,99],[105,107,112,117,118,120,121,122,128,129,131,135,136,189,190,191],[192,229,230,237,289,71,78,32,86,89,93,94,95,96,97,103],[108,109,110,113,114,119,124,125,127,132,133,134,138,139,145,168],[170,201,238,263,298,31,91,98,106,111,115,126,137,140,141,142],[144,147,148,151,152,180,199,206,211,233,241,242,245,246,290,291],[90,116,45,143,149,150,154,159,160,164,165,166,167,169,171,177],[178,179,183,184,193,200,202,203,205,210,212,213,214,216,225,227],[228,232,234,236,239,240,243,248,338,44,153,155,156,157,158,161],[172,181,182,185,188,194,195,196,197,198,204,207,215,217,218,219],[220,221,222,223,224,226,231,235,247,249,250,270,271,278,288,293],[296,297,299,308,309,312,313,315,317,329,330,35,42,162,163,173],[174,175,176,186,187,208,209,244,252,253,254]]
def s24_d_3 : LLN := [[w73,w38,w10,w6],[w5,w51,w74,w3],[w73,w5,w51,w38],[w73,w51,w75,w12],[w73,w76,w6,w12],[w73,w77,w0,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : r5 true s24_T 3 s24_d_3 := dy0 (nl := 0) (nx := []) (jx0 s24_P 0 []) s24_cfg (r6 true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := p9 s24_d_3
theorem s24_n_3 : 6 = s24_d_3.length := rfl
def s24_d_4_0 : LLN := [[w38,w0,w78,w3,w41],[w79,w8,w10,w3,w41],[w38,w10,w3,w6,w80],[w73,w8,w10,w6,w12],[w8,w81,w10,w3,w12],[w73,w51,w8,w10,w12],[w73,w8,w10,w3,w37],[w8,w74,w10,w3],[w73,w38,w8,w10,w3],[w38,w0,w82,w3,w41],[w83,w0,w8,w3,w41],[w51,w38,w0,w1,w41],[w84,w8,w3,w1,w12],[w73,w5,w8,w6,w12],[w5,w8,w81,w3,w12],[w5,w51,w38,w3,w80],[w73,w5,w51,w8,w12],[w5,w8,w74,w3],[w73,w5,w38,w8,w3],[w84,w8,w85,w3,w12],[w86,w0,w50,w3,w41],[w51,w86,w0,w3,w41],[w87,w8,w3,w12,w35],[w75,w50,w3,w12,w80],[w73,w8,w6,w12,w35],[w8,w81,w3,w12,w35],[w51,w75,w3,w12,w80],[w73,w51,w8,w12,w35],[w73,w75,w8,w3,w12],[w51,w0,w88,w12,w41],[w76,w3,w6,w12,w80],[w7,w76,w3,w12,w80],[w73,w8,w76,w3,w12],[w89,w8,w3,w12,w80],[w28,w87,w8,w3,w12],[w28,w73,w8,w6,w12],[w90,w8,w3,w12,w80],[w28,w8,w81,w3,w12],[w28,w73,w51,w8,w12],[w91,w0,w3,w12,w80],[w73,w51,w0,w6,w12],[w73,w0,w8,w6,w37],[w0,w8,w74,w3,w6],[w73,w38,w0,w8,w6],[w73,w0,w92,w6,w12],[w73,w0,w93,w6,w12],[w7,w73,w51,w0,w12],[w0,w8,w81,w3,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_0 : r5 true s24_T 4 s24_d_4_0 := dy0 (nl := 6) (nx := s24_x_3) (jx0 s24_P 33 [14470888695321586924,2002081811657837515,1237699219030409439,16622211885]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_1 : LLN := [[w38,w0,w8,w81,w3],[w73,w51,w0,w8,w37],[w51,w0,w8,w74,w3],[w73,w51,w38,w0,w8],[w94,w73,w51,w0,w12],[w95,w73,w51,w0,w12],[w0,w96,w8,w74,w3],[w97,w0,w8,w74,w3],[w0,w50,w98,w6,w12],[w8,w99,w100,w3,w12],[w0,w8,w99,w3,w101],[w102,w8,w100,w3,w101],[w91,w102,w0,w8,w12],[w91,w102,w0,w3,w12],[w7,w51,w102,w0,w37],[w103,w8,w100,w3,w101],[w104,w69,w8,w6,w12],[w105,w0,w8,w3,w101],[w106,w105,w0,w8,w3],[w91,w0,w3,w37,w41],[w104,w91,w0,w8,w12],[w0,w8,w107,w3,w37],[w108,w8,w3,w12,w41],[w109,w8,w3,w110,w41],[w0,w8,w111,w3,w6],[w91,w0,w3,w112,w41],[w7,w104,w51,w0,w112],[w7,w104,w51,w0,w37],[w91,w0,w8,w113,w12],[w51,w91,w0,w37,w41],[w7,w51,w0,w113,w37],[w7,w104,w91,w0,w12],[w7,w51,w0,w84,w12],[w114,w8,w115,w3,w12],[w0,w8,w116,w37,w117],[w118,w0,w8,w37,w117],[w8,w116,w119,w37,w120],[w118,w0,w8,w116,w120],[w0,w8,w116,w121,w120],[w118,w0,w8,w121,w120],[w122,w0,w8,w111,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_1 : r5 true s24_T 4 s24_d_4_1 := dy0 (nl := 6) (nx := s24_x_3) (jx0 s24_P 15 [16139513668579474573,49923824384]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4 : LLN := (s24_d_4_0 ++ s24_d_4_1)
theorem s24_l_4 : r5 true s24_T 4 s24_d_4 := (r7 s24_l_4_0 s24_l_4_1)
def s24_x_4 := p9 s24_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_4 : 89 = s24_d_4.length := by decide +kernel
def s24_d_5_0 : LLN := [[w8,w10,w3,w15,w12,w41],[w38,w0,w8,w3,w15,w41],[w104,w0,w8,w3,w15,w12],[w123,w0,w8,w3,w15,w12],[w0,w8,w3,w6,w32,w41],[w51,w0,w8,w3,w32,w41],[w124,w8,w3,w12,w41],[w125,w0,w8,w3,w12,w41],[w0,w78,w8,w3,w12,w41],[w51,w38,w4,w0,w3,w41],[w0,w126,w8,w3,w41],[w127,w0,w8,w3,w12],[w11,w38,w8,w10,w3,w41],[w8,w10,w3,w6,w12,w80],[w51,w8,w10,w3,w12,w80],[w8,w10,w3,w37,w80],[w38,w8,w10,w3,w80],[w73,w8,w10,w3,w12],[w128,w0,w8,w3,w12,w41],[w38,w0,w10,w3,w6,w41],[w0,w8,w129,w6,w12,w41],[w9,w0,w8,w6,w12,w41],[w0,w8,w82,w3,w12,w41],[w7,w51,w0,w10,w12,w41],[w7,w38,w0,w10,w3,w41],[w9,w51,w0,w8,w12,w41],[w0,w8,w129,w3,w37,w41],[w9,w0,w8,w3,w37,w41],[w9,w38,w0,w8,w3,w41],[w9,w0,w8,w3,w130,w41],[w9,w0,w8,w3,w131,w41],[w0,w8,w1,w6,w12,w41],[w51,w0,w8,w1,w12,w41],[w38,w0,w8,w3,w1,w41],[w104,w0,w8,w3,w1,w12],[w132,w0,w8,w3,w1,w12],[w0,w8,w133,w6,w12,w41],[w5,w8,w3,w134,w12,w41],[w5,w38,w8,w3,w31,w41],[w5,w8,w3,w6,w12,w80],[w5,w51,w8,w3,w12,w80],[w5,w38,w8,w3,w80],[w73,w5,w8,w3,w12],[w5,w38,w0,w50,w3,w41],[w5,w51,w38,w0,w3,w41],[w135,w0,w8,w3,w12],[w5,w84,w8,w3,w12],[w28,w8,w3,w134,w12,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_0 : r5 true s24_T 5 s24_d_5_0 := dy0 (nl := 89) (nx := s24_x_4) (jx0 s24_P 191 [6269611093876216354,5384812272209882348,3675789921361214244,3734096527048740300,13824557588973047075,17459649044941167290,1090313262683970464,281285223264256,2700420370447213360,4945779984220533405,6317726106010718017,17712955352869271725,17128089106107194144,16155468435485830944,13392596099579846193,4447152168659544870,3463614253456274224,68006656]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_1 : LLN := [[w0,w8,w3,w134,w37,w41],[w38,w0,w8,w3,w134,w41],[w0,w67,w8,w3,w37,w41],[w0,w8,w3,w6,w136,w41],[w51,w0,w8,w3,w136,w41],[w30,w8,w76,w3,w12,w41],[w38,w30,w0,w3,w6,w41],[w8,w68,w3,w31,w12,w41],[w38,w0,w8,w68,w3,w41],[w38,w0,w68,w3,w41],[w104,w0,w8,w68,w3,w12],[w38,w137,w0,w3,w41],[w104,w137,w0,w8,w3,w12],[w138,w8,w3,w12,w41],[w139,w0,w8,w3,w12,w41],[w104,w26,w0,w8,w6,w12],[w0,w140,w8,w3,w12,w41],[w8,w76,w3,w31,w12,w41],[w28,w141,w8,w3,w12,w41],[w142,w0,w8,w3,w12,w41],[w0,w141,w3,w6,w12,w41],[w70,w0,w3,w6,w12,w41],[w7,w51,w0,w31,w12,w41],[w7,w70,w0,w3,w12,w41],[w0,w143,w8,w3,w12,w41],[w38,w0,w141,w3,w41],[w70,w0,w8,w3,w37,w41],[w70,w38,w0,w8,w3,w41],[w70,w38,w0,w3,w41],[w0,w85,w3,w6,w12,w41],[w7,w0,w85,w3,w12,w41],[w38,w0,w8,w85,w3,w41],[w144,w0,w8,w85,w3,w41],[w104,w0,w8,w85,w3,w12],[w0,w29,w3,w6,w12,w41],[w104,w0,w29,w8,w3,w12],[w0,w50,w8,w3,w145,w41],[w0,w8,w3,w6,w145,w41],[w7,w0,w8,w3,w145,w41],[w51,w0,w8,w3,w145,w41],[w86,w0,w8,w3,w41],[w11,w8,w146,w3,w12,w41],[w11,w104,w0,w8,w6,w12],[w11,w104,w51,w0,w8,w12],[w79,w0,w8,w3,w41],[w11,w84,w8,w3,w12],[w0,w8,w146,w3,w37,w41],[w38,w0,w8,w146,w3,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_1 : r5 true s24_T 5 s24_d_5_1 := dy0 (nl := 89) (nx := s24_x_4) (jx0 s24_P 174 [4756429133810032443,13821478123797135050,17527956718687138994,1093546970723454928,11572891689746870541,5736226390857025067,6287309921016108858,2496386431454957419,7717113815751598786,7723944609858654482,3752678225625662223,3517288289003495665,9782114107484375985,1029939690573647057,13092099568421433585,13021235676403799227,279487316122907826,293890331302236464]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_2 : LLN := [[w0,w8,w146,w3,w147,w41],[w148,w0,w8,w146,w3,w41],[w0,w8,w3,w6,w149,w41],[w7,w0,w8,w3,w149,w41],[w150,w0,w8,w3,w41],[w0,w151,w8,w3,w41],[w152,w0,w8,w3,w41],[w50,w8,w3,w12,w35,w80],[w8,w3,w6,w12,w35,w80],[w7,w8,w3,w12,w35,w80],[w51,w8,w3,w12,w35,w80],[w75,w8,w3,w12,w80],[w73,w8,w3,w12,w35],[w75,w0,w50,w3,w12,w41],[w51,w0,w153,w3,w12,w41],[w51,w75,w0,w3,w12,w41],[w0,w8,w3,w154,w12,w41],[w0,w8,w3,w88,w12,w41],[w0,w8,w3,w155,w12,w41],[w0,w8,w156,w3,w12,w41],[w8,w76,w3,w12,w80],[w0,w76,w3,w6,w12,w41],[w7,w0,w76,w3,w12,w41],[w0,w8,w3,w157,w12,w41],[w158,w0,w8,w3,w12,w41],[w0,w8,w3,w159,w12,w41],[w0,w160,w3,w6,w12,w41],[w0,w50,w8,w23,w12,w41],[w7,w0,w8,w23,w12,w41],[w161,w0,w8,w3,w12,w41],[w0,w8,w3,w162,w12,w41],[w7,w0,w8,w163,w12,w41],[w28,w50,w8,w3,w12,w80],[w28,w8,w3,w6,w12,w80],[w28,w7,w8,w3,w12,w80],[w28,w51,w8,w3,w12,w80],[w28,w73,w8,w3,w12],[w0,w89,w8,w3,w12,w41],[w0,w8,w3,w164,w12,w41],[w90,w0,w8,w3,w12,w41],[w165,w0,w8,w3,w12,w41],[w87,w0,w8,w3,w12],[w0,w50,w3,w6,w12,w80],[w73,w0,w50,w8,w3,w12],[w51,w0,w3,w6,w12,w80],[w0,w8,w3,w6,w37,w80],[w38,w0,w8,w3,w6,w80],[w73,w0,w8,w3,w6,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_2 : r5 true s24_T 5 s24_d_5_2 := dy0 (nl := 89) (nx := s24_x_4) (jx0 s24_P 223 [7722374499128292459,1351843718909071659,12741891411438938923,14030598186843944627,139747966858998466,17300995821911936989,77083462257942482,15842289173103708096,2252076560407211777,15924785164441402162,8360210333894635777,15123423979119910853,3424092073060472964,3752679300960416143,1226088579713036561,3745044629963226889,10673466179404771825,2590619948245316345,6287094399301792799,16318602288404100160,411251563055481329,14141127968230684083,7172347]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_3 : LLN := [[w73,w0,w8,w6,w12],[w7,w51,w0,w3,w12,w80],[w7,w73,w0,w8,w3,w12],[w51,w0,w8,w81,w3,w12],[w0,w8,w81,w3,w12],[w51,w0,w8,w3,w37,w80],[w51,w38,w0,w8,w3,w80],[w73,w51,w0,w8,w3,w12],[w73,w51,w0,w8,w12],[w73,w0,w8,w3,w37],[w0,w8,w74,w3],[w73,w38,w0,w8,w3],[w94,w73,w0,w8,w3,w12],[w73,w0,w8,w92,w3,w12],[w95,w73,w0,w8,w3,w12],[w73,w0,w93,w8,w3,w12],[w0,w50,w8,w3,w98,w12],[w0,w8,w3,w98,w6,w12],[w7,w0,w8,w3,w98,w12],[w51,w0,w8,w3,w98,w12],[w0,w8,w3,w98,w37],[w0,w50,w8,w99,w3,w12],[w102,w50,w8,w100,w3,w12],[w69,w102,w50,w8,w3,w12],[w7,w102,w0,w50,w3,w12],[w51,w102,w0,w50,w8,w12],[w102,w0,w50,w8,w3,w101],[w102,w0,w50,w8,w6,w12],[w102,w0,w50,w3,w6,w12],[w102,w0,w50,w8,w3,w37],[w102,w2,w8,w3,w6,w12],[w109,w102,w8,w3,w6,w12],[w7,w102,w0,w8,w6,w12],[w51,w102,w0,w3,w6,w12],[w102,w0,w8,w3,w6,w37],[w7,w102,w0,w8,w3,w112],[w7,w51,w102,w0,w8,w12],[w7,w51,w102,w0,w3,w12],[w7,w102,w0,w8,w3,w37],[w51,w166,w0,w8,w3,w12],[w51,w102,w0,w8,w3,w37],[w69,w8,w100,w3,w12,w41],[w0,w8,w100,w3,w101,w41],[w106,w0,w8,w100,w3,w41],[w8,w100,w3,w101,w41],[w106,w8,w100,w3,w41],[w103,w50,w8,w100,w3,w12],[w8,w100,w3,w6,w12,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_3 : r5 true s24_T 5 s24_d_5_3 := dy0 (nl := 89) (nx := s24_x_4) (jx0 s24_P 226 [1081071844831065375,1112659654080144372,13214119529966232053,4595075899557212885,2828020046401856501,2264509203309983295,15543839902054740518,8212101998000939251,4566917083181067025,3111789022175968183,17477382482126222313,18397174732004954637,2457201484026507036,3183131173923830715,9510392379798058767,3870615816732636447,613044887655108539,17501430064111753247,10516109911141773800,6107809634280152880,9366114568984699893,6138436231012875295,14050139576318532275,2317118632210468619,4292624176904270412,8570954975661473570,195747927510556514]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_4 : LLN := [[w8,w100,w3,w12,w37,w41],[w8,w100,w3,w37,w41],[w38,w8,w100,w3,w41],[w69,w167,w0,w8,w3,w12],[w69,w50,w8,w168,w3,w12],[w69,w106,w8,w3,w41],[w69,w167,w8,w3,w12],[w69,w8,w3,w6,w12,w41],[w69,w38,w8,w3,w41],[w104,w69,w8,w3,w12],[w51,w0,w8,w3,w37,w41],[w0,w8,w3,w101,w169],[w0,w8,w3,w6,w101,w41],[w0,w8,w3,w101,w120],[w106,w0,w8,w3,w169],[w105,w0,w50,w8,w3,w12],[w91,w0,w8,w3,w12,w41],[w0,w50,w3,w6,w37,w41],[w104,w0,w50,w8,w6,w12],[w91,w0,w8,w6,w12,w41],[w91,w0,w8,w12,w41],[w91,w0,w3,w6,w12,w41],[w91,w0,w3,w12,w41],[w170,w0,w8,w3,w37,w41],[w170,w0,w8,w3,w41],[w104,w0,w50,w8,w3,w37],[w0,w8,w3,w171,w41],[w172,w0,w50,w8,w3,w12],[w173,w0,w8,w3,w12],[w0,w84,w50,w8,w3,w12],[w0,w8,w107,w3,w12],[w2,w8,w3,w174,w12,w41],[w0,w8,w3,w6,w110,w41],[w175,w109,w8,w3,w12,w41],[w0,w8,w3,w6,w176,w41],[w0,w8,w3,w6,w112,w41],[w7,w51,w0,w6,w12,w41],[w7,w104,w0,w8,w6,w12],[w51,w0,w3,w6,w37,w41],[w0,w8,w116,w6,w12,w41],[w118,w0,w8,w6,w12,w41],[w0,w8,w116,w6,w37,w41],[w118,w0,w8,w6,w37,w41],[w0,w8,w3,w6,w37,w120],[w104,w0,w8,w3,w6,w37],[w0,w8,w3,w6,w37,w41],[w38,w0,w8,w3,w6,w120],[w172,w0,w8,w3,w6,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_4 : r5 true s24_T 5 s24_d_5_4 := dy0 (nl := 89) (nx := s24_x_4) (jx0 s24_P 178 [4263566526943244843,3180152026020588395,2649045119741010610,4548111314477785932,5486723771620705484,2456912348158304819,16254048649589862495,858953048401686817,17450272066791405573,12822559562585153505,1955763346317053730,12876269878045159970,579592927066589986,2460691994883455872,5816697324496302128,12746311882822119925,157501354034770]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_5 : LLN := [[w0,w84,w8,w3,w6,w12],[w0,w177,w8,w3,w112,w41],[w0,w177,w8,w3,w178,w41],[w7,w51,w0,w3,w112,w41],[w7,w104,w0,w8,w3,w112],[w51,w0,w8,w3,w112,w41],[w0,w8,w3,w112,w120],[w7,w51,w0,w3,w37,w41],[w7,w104,w51,w0,w8,w12],[w51,w91,w0,w8,w12,w41],[w7,w51,w0,w8,w113,w12],[w7,w51,w0,w12,w37,w41],[w7,w51,w0,w37,w41],[w7,w91,w0,w3,w12,w41],[w7,w104,w51,w0,w12],[w0,w8,w3,w171,w37,w41],[w7,w104,w0,w8,w3,w37],[w7,w172,w0,w8,w3,w12],[w7,w0,w84,w8,w3,w12],[w114,w0,w8,w113,w3,w12],[w51,w0,w8,w3,w179,w41],[w51,w180,w0,w8,w3,w12],[w51,w0,w8,w3,w37,w117],[w51,w0,w8,w115,w3,w12],[w51,w0,w8,w113,w3,w37],[w118,w51,w0,w8,w12,w41],[w51,w0,w8,w116,w37,w41],[w118,w51,w0,w8,w37,w41],[w51,w0,w8,w3,w37,w120],[w104,w51,w0,w8,w3,w37],[w51,w172,w0,w8,w3,w12],[w51,w0,w84,w8,w3,w12],[w0,w8,w116,w12,w120],[w118,w0,w8,w3,w12,w120],[w118,w0,w8,w12,w120],[w8,w116,w3,w119,w37,w41],[w8,w3,w119,w37,w41],[w118,w0,w8,w116,w3,w41],[w0,w8,w116,w3,w37,w181],[w0,w8,w116,w3,w37,w120],[w0,w8,w116,w37,w120],[w118,w0,w8,w3,w37,w120],[w118,w0,w8,w37,w120],[w172,w0,w8,w3,w37],[w0,w84,w8,w3,w37],[w0,w8,w3,w14,w12,w120],[w0,w8,w111,w3],[w38,w172,w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_5 : r5 true s24_T 5 s24_d_5_5 := dy0 (nl := 89) (nx := s24_x_4) (jx0 s24_P 243 [3452856770452683568,15128033021317030176,6857908091197788914,12832147478767670513,6857580321054019362,3887218008798930418,3389830306624420911,6572433091398184993,1730856483367024917,17460327504831340290,10445359512653402893,17704497893026639650,12757325277620692533,1969510174843515152,4255111215423930289,5384813876505654095,17086569923493289690,2220568250240971599,2283626199636139793,1926046910768741371,12442508969265310497,12326698198433397755,7731313552402225843,2937027878665808715,16916058047065827695,1322446763469490]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_6 : LLN := [[w0,w8,w42,w3,w12,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_6 : r5 true s24_T 5 s24_d_5_6 := dy0 (nl := 89) (nx := s24_x_4) (jx0 s24_P 2 [145]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5 : LLN := ((s24_d_5_0 ++ (s24_d_5_1 ++ s24_d_5_2)) ++ ((s24_d_5_3 ++ s24_d_5_4) ++ (s24_d_5_5 ++ s24_d_5_6)))
theorem s24_l_5 : r5 true s24_T 5 s24_d_5 := (r7 (r7 s24_l_5_0 (r7 s24_l_5_1 s24_l_5_2)) (r7 (r7 s24_l_5_3 s24_l_5_4) (r7 s24_l_5_5 s24_l_5_6)))
def s24_x_5 := p9 s24_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_5 : 289 = s24_d_5.length := by decide +kernel
def s24_d_6_0 : LLN := [[w0,w8,w3,w15,w12,w41],[w182,w0,w8,w3,w12,w41],[w0,w8,w3,w32,w41],[w4,w8,w10,w3,w12,w41],[w4,w0,w8,w3,w6,w12,w41],[w51,w4,w0,w8,w3,w12,w41],[w38,w4,w0,w8,w3,w41],[w104,w4,w0,w8,w3,w12],[w11,w8,w10,w3,w12,w41],[w8,w10,w3,w12,w80],[w0,w50,w8,w10,w3,w12,w41],[w0,w8,w10,w3,w6,w12,w41],[w7,w0,w8,w10,w3,w12,w41],[w51,w0,w8,w10,w3,w12,w41],[w0,w8,w10,w3,w37,w41],[w38,w0,w8,w10,w3,w41],[w0,w8,w129,w3,w12,w41],[w9,w0,w8,w3,w12,w41],[w0,w8,w3,w1,w12,w41],[w0,w8,w133,w3,w12,w41],[w5,w30,w8,w3,w12,w41],[w5,w8,w3,w31,w12,w41],[w5,w8,w3,w12,w80],[w5,w0,w50,w8,w3,w12,w41],[w5,w0,w8,w3,w6,w12,w41],[w7,w5,w0,w8,w3,w12,w41],[w5,w51,w0,w8,w3,w12,w41],[w5,w38,w0,w8,w3,w41],[w104,w5,w0,w8,w3,w12],[w0,w8,w3,w134,w12,w41],[w0,w67,w8,w3,w12,w41],[w0,w8,w3,w136,w41],[w28,w30,w8,w3,w12,w41],[w30,w0,w8,w3,w6,w12,w41],[w51,w30,w0,w8,w3,w12,w41],[w30,w0,w8,w3,w37,w41],[w38,w30,w0,w8,w3,w41],[w0,w8,w68,w3,w12,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_0 : r5 true s24_T 6 s24_d_6_0 := dy0 (nl := 289) (nx := s24_x_5) (jx0 s24_P 902 [155524408729090284,1246309845643407483,12695651013658900564,7455539038321313207,4266706248562914133,1231802752418132915,9791178619324539602,12690632270061503713,3287891761130647561,12737253007244950475,4381098841488348101,1347294416472296483,3225107622359370786,16163519183426732701,1242630914991719201,3225474547585903409,216343248166191234,15133713270738807514,148422137695244075,5596370492959228350,14609943843709317856,14839640115735169465,18289853248233931528,15929496432667754560,12950841677792400118,17998270025537278906,10021654053255068433,4880153526488060299,2460287334267722817,13669201265780632939,7774047154180448500,445301319644418593,8002669729388955136,8608160170830377247,4611883388060591440,393876174844007791,702050414944570654,861017795532620595,1439087217031643568,240137700903305492,1945757925598332470,6994481867221513200,9683502626724341060,16196337341938274256,700486241052795426,414331831492672002,14437468592830382894,18281135475251285797,13861194768905667168,6642815831421967365,17319959275560968223,2052237367488749424,1958418241679593219,14052292651876626482,5413962112066088197,15801744284819868523,15795210054209887116,13021230468487754459,5427390673443315965,2233790937781437915,7139317015694278662,17355521793010110955,4013307602744434884,2726790782402395,6591921717243101460,2688780327640449026,2242862847349220594,16221407379988168487,38631376710905857,19140574702665883,2234049300575135706,901828413851237559,5709266850956948402,4265343751652615102,15254392510332156707,12861475383347165735,2455061216096100902,10596391783278322251,7364379926650356531,1980186494144477948,2884592232304960]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_1 : LLN := [[w137,w0,w8,w3,w12,w41],[w26,w8,w3,w31,w12,w41],[w26,w0,w8,w3,w6,w12,w41],[w7,w26,w0,w8,w3,w12,w41],[w38,w26,w0,w8,w3,w41],[w104,w26,w0,w8,w3,w12],[w28,w8,w3,w31,w12,w41],[w0,w50,w8,w3,w31,w12,w41],[w0,w8,w3,w31,w6,w12,w41],[w7,w0,w8,w3,w31,w12,w41],[w51,w0,w8,w3,w31,w12,w41],[w0,w141,w8,w3,w12,w41],[w70,w0,w8,w3,w12,w41],[w0,w8,w3,w31,w37,w41],[w38,w0,w8,w3,w31,w41],[w0,w8,w85,w3,w12,w41],[w0,w29,w8,w3,w12,w41],[w0,w8,w3,w145,w41],[w11,w71,w8,w3,w12,w41],[w11,w0,w50,w8,w3,w12,w41],[w11,w0,w8,w3,w6,w12,w41],[w11,w7,w0,w8,w3,w12,w41],[w11,w51,w0,w8,w3,w12,w41],[w11,w38,w0,w8,w3,w41],[w11,w104,w0,w8,w3,w12],[w0,w8,w146,w3,w12,w41],[w183,w0,w8,w3,w12,w41],[w0,w8,w3,w149,w41],[w71,w0,w8,w3,w6,w12,w41],[w7,w71,w0,w8,w3,w12,w41],[w71,w0,w8,w3,w37,w41],[w38,w71,w0,w8,w3,w41],[w8,w3,w12,w35,w80],[w0,w50,w8,w3,w12,w35,w41],[w0,w8,w3,w6,w12,w35,w41],[w7,w0,w8,w3,w12,w35,w41],[w51,w0,w8,w3,w12,w35,w41],[w0,w153,w8,w3,w12,w41],[w75,w0,w8,w3,w12,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_1 : r5 true s24_T 6 s24_d_6_1 := dy0 (nl := 289) (nx := s24_x_5) (jx0 s24_P 884 [1235114086253146115,2477685902029440033,461332123121340658,228452566793580640,4590278285309444102,3523719727701716028,17879091696771712707,12784395126148123537,16479432693545864228,3891120742565459648,12762831955829604144,9250231141845184526,15897939714963933286,576531138390903299,9273485293465499694,128264836907786736,3332434063169945656,14249141872747283995,16200556175962549763,6071434017825325233,11885530351718659954,4662217051159396431,17429024048483619857,1086194545625808784,12944369732902983155,212711187382247907,4256363102819531371,12521890542145551025,2264145593499038779,2504776439878038708,1582647135137976171,13991589138565647291,3713221205051911208,6557253315189862735,17894900580203172260,2927957891668378437,4760606371622204216,9463736147218102100,3814849617481401219,16255446955201028077,11207208505675407751,3144041005615982320,3675133057137852166,15001552408514960315,217164473717734590,12911849963278770767,12696709137537421819,13528689840229015305,5414648773748241483,13338461123753849195,12818575892312964027,5798229882974221490,4517116332711292981,3218274492559633,4134170262176477339,717868808113807547,1230220758798262687,12920275055968273311,6302018162387083703,7557223656303501792,2163028741345180783,14338404918043345377,13650176996391287755,3619497655739489057,12766854175285031859,12367794083659311283,12876982164434676651,3110698076121349366,7717465979649485627,10478513773493011634,3128642934355487563,10583766921003859567,16149372878364930784,3481282880788768758,5701728085131665007,251076212153577525,438027874541240897,405104001844623296,2167465403293238276,2454764708703982658,8961307838593122304,538069465860165046,17295035459446901333,698581151368191828]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_2 : LLN := [[w0,w8,w184,w3,w12,w41],[w185,w0,w8,w3,w12,w41],[w0,w8,w76,w3,w12,w41],[w0,w160,w8,w3,w12,w41],[w0,w8,w3,w23,w12,w41],[w0,w8,w163,w3,w12,w41],[w28,w8,w3,w12,w80],[w28,w0,w50,w8,w3,w12,w41],[w28,w0,w8,w3,w6,w12,w41],[w28,w7,w0,w8,w3,w12,w41],[w28,w51,w0,w8,w3,w12,w41],[w0,w50,w8,w3,w12,w80],[w0,w8,w3,w6,w12,w80],[w7,w0,w8,w3,w12,w80],[w51,w0,w8,w3,w12,w80],[w0,w8,w3,w37,w80],[w38,w0,w8,w3,w80],[w73,w0,w8,w3,w12],[w0,w8,w3,w98,w12],[w102,w0,w50,w8,w3,w12],[w102,w0,w8,w3,w6,w12],[w7,w102,w0,w8,w3,w12],[w51,w102,w0,w8,w3,w12],[w102,w0,w8,w3,w37],[w0,w50,w8,w100,w3,w12,w41],[w50,w8,w100,w3,w12,w41],[w8,w100,w3,w12,w41],[w69,w0,w50,w8,w3,w12,w41],[w69,w50,w8,w3,w12,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_2 : r5 true s24_T 6 s24_d_6_2 := dy0 (nl := 289) (nx := s24_x_5) (jx0 s24_P 902 [14924929577496100928,8603354217323435558,9003263278093260039,6302026480935240316,9442272783481115616,430444525878809587,9176068715667621912,1470037863538892310,1263753751827880960,2855037046264709185,8643946263575789894,17401979617490899218,15859653868677275527,5870292941477609953,1765801805832544325,4689005436867878130,1248930273232814081,1153007354546886241,16236308090179432337,17872544548161325202,9160789969885761943,17337522808854458984,14392271969805893463,9160825155066458161,17586611188038934310,4697320774528790850,2452248488655909019,10786721488332586607,11466858933446122002,18145612574889828142,8871021438673552208,13255869807165879794,9186210707286404223,157880762131616157,2423263683332813312,1964396816311480985,2453039178220446235,13335600670880772099,1134051388883957173,5703162162614630097,17430546152418991910,6749547521012358135,1377560162167139235,13310839395158848017,13311154757946620602,10023519133558700218,3180015830122935785,14173607247698244111,13970964232770066834,3820463333400808488,13220135238127776431,3477891287120327483,17336592643444966144,10374024904705023911,4301658628245371824,8106488127515823027,10013665170310600456,6167982669983287727,13051635684251079061,822734542318643952,13127720616935591683,10426134107082486513,8716487706019850489,14203317242904148747,7561694339543117617,10337155082080157279,12805300654254963897,2054469045300757329,12619571666260961529,17325336737813295544,6035888089068805048,10427855261467344949,17811521687518558481,12758910426943545204,12338371277051870744,17982724817382226611,2316805338131689400,801812021223830671,16929789826191258146,9740719802493730,2441059570747105890,17488318474360335823,195391325420453645,17447630161328343472,155075128026710872,2567934017404935666,16078457746730639180,26544055041]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_3 : LLN := [[w69,w8,w3,w12,w41],[w7,w0,w50,w3,w12,w41],[w7,w0,w8,w3,w12,w41],[w51,w0,w50,w8,w12,w41],[w51,w0,w8,w3,w12,w41],[w0,w50,w8,w3,w101,w41],[w0,w8,w3,w101,w41],[w106,w0,w50,w8,w3,w41],[w0,w50,w8,w3,w12,w169],[w167,w0,w50,w8,w3,w12],[w0,w50,w8,w3,w6,w12,w41],[w0,w50,w8,w6,w12,w41],[w0,w50,w3,w6,w12,w41],[w0,w50,w8,w3,w12,w37,w41],[w0,w50,w8,w3,w37,w41],[w38,w0,w50,w8,w3,w41],[w0,w50,w8,w3,w12,w120],[w104,w0,w50,w8,w3,w12],[w2,w0,w8,w3,w6,w12,w41],[w0,w8,w3,w6,w174,w12,w41],[w175,w0,w8,w3,w6,w12,w41],[w109,w0,w8,w3,w6,w12,w41],[w7,w0,w8,w3,w6,w12,w41],[w7,w0,w8,w6,w12,w41],[w51,w0,w8,w3,w6,w12,w41],[w51,w0,w3,w6,w12,w41],[w0,w8,w3,w6,w12,w37,w41],[w0,w8,w3,w6,w37,w41],[w19,w0,w8,w3,w6,w12,w41],[w38,w0,w8,w3,w6,w41],[w0,w8,w3,w6,w12,w25,w41],[w13,w0,w8,w3,w6,w12,w41],[w0,w8,w3,w6,w12,w120],[w104,w0,w8,w3,w6,w12],[w0,w8,w3,w6,w12,w186,w41],[w187,w0,w8,w3,w6,w12,w41],[w7,w0,w177,w8,w3,w12,w41],[w7,w22,w0,w8,w3,w12,w41],[w0,w50,w8,w3,w12,w41],[w0,w8,w3,w6,w12,w41],[w7,w0,w8,w3,w12,w112,w41],[w7,w0,w8,w3,w112,w41],[w0,w8,w3,w112,w41],[w7,w0,w8,w3,w178,w41],[w7,w51,w0,w8,w3,w12,w41],[w7,w51,w0,w8,w12,w41],[w7,w51,w0,w3,w12,w41],[w7,w0,w8,w3,w12,w37,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_3 : r5 true s24_T 6 s24_d_6_3 := dy0 (nl := 289) (nx := s24_x_5) (jx0 s24_P 914 [5492178105600779139,17637119949921181480,2893083594201387037,800288561030094668,3904099872418965028,1950360212767187712,1956288616260400452,17447615822820651442,4661924229417394802,4349163768028812305,15777065729558274658,7071419914176948978,1308297749612202763,11755419093856036385,2954888163654623587,1874024652558385430,12622621226201910094,1954758097408829391,10426038754074110306,2925978227574973993,2356985842320142888,12690563972965981995,12732251389366176523,2306369683907618592,1230210719690195423,16131032613206006027,13598902610602882049,2457824288358932935,1287749246579271922,7953275536772836897,2442693852580142950,1779401314035103330,17454723175746351883,16087172271393874552,860769311821796625,17441890690224818978,17468091522960027933,1090522149326421773,10091195726042368807,147248945239755531,2461236846378781106,2493060840307108187,2458414670708019679,13479800766071443935,13116173023713821472,18356303405756888673,17422087245534750235,1084261263169798429,15068464025544113369,2158316165189630923,13792432055854877681,1955185603006901427,2461550520970650747,7359643132376783995,3415786137432914779,1244329687752947305,10356013819279708484,13001756834613215017,17807760014101851324,13946393589388328795,5529498191705904368,7731542557323086657,14029323260353538891,12763795869432656560,1281188005951914674,7089442197399961732,13990352767267108443,17849935172306311089,8463806843160678941,8025906030615853887,16949000040477582947,12773366005756586769,212265109767008300,9381033423388787491,12759019193143266080,2477636252744176704,7069660767931015346,14389594320593640290,3754614185432191297,12804788318884471263,2157825280475013441,3619259340812300803,17454810936073132602,2159442215973233437,12861206458387456307,1986564319071095584,1955039611581477403,12829668050177482510,17481832647414591265,2967623806843052829,13776334388498472434,2159092420378278906,7071408093173198641,2189506362964636150,13456486585756023855,1]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_4 : LLN := [[w7,w0,w8,w3,w37,w41],[w7,w38,w0,w8,w3,w41],[w7,w0,w8,w3,w12,w25,w41],[w13,w7,w0,w8,w3,w12,w41],[w7,w0,w8,w3,w12,w120],[w7,w104,w0,w8,w3,w12],[w51,w0,w188,w8,w3,w12,w41],[w51,w114,w0,w8,w3,w12,w41],[w51,w0,w8,w3,w12,w117],[w51,w0,w8,w113,w3,w12],[w51,w0,w8,w3,w12,w37,w41],[w51,w0,w8,w3,w37,w41],[w19,w51,w0,w8,w3,w12,w41],[w51,w38,w0,w8,w3,w41],[w51,w0,w8,w3,w12,w120],[w104,w51,w0,w8,w3,w12],[w0,w8,w116,w3,w12,w41],[w118,w0,w8,w3,w12,w41],[w0,w8,w3,w12,w37,w120],[w0,w8,w116,w3,w37,w41],[w118,w0,w8,w3,w37,w41],[w0,w8,w3,w37,w120],[w104,w0,w8,w3,w37],[w0,w8,w3,w14,w12,w41],[w0,w8,w189,w3,w12,w41],[w0,w8,w3,w37,w41],[w19,w0,w8,w3,w12,w120],[w38,w0,w8,w3,w120],[w0,w190,w8,w3,w12,w41],[w191,w0,w8,w3,w12,w41],[w0,w8,w3,w12,w25,w120],[w0,w8,w42,w3,w12,w41],[w0,w45,w8,w3,w12,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_4 : r5 true s24_T 6 s24_d_6_4 := dy0 (nl := 289) (nx := s24_x_5) (jx0 s24_P 915 [2157950939140699059,10313678051158908867,17445568075695858219,5415211663424074459,1016425595791941810,12835851721891754418,12876401843118349090,8872698196980210476,6302111621445447977,16263028640531553778,8001598015501980193,12804033989396312515,8026010591319424702,3486276218019814387,296666254625058971,9699455923197657567,13068145147993270198,12916850819921616373,296657060569507250,17947285103381426630,16097890228621820957,4689444667860763969,12926489773071921547,4689411135150961587,1531750601840664049,17924085101678815217,9520037049618140347,14132621428855144127,3220835380365669392,16197495962575483147,15417263659047224560,9225074266261860876,1287848525275735990,13744812763826222523,16109690285487709026,2045478886438063169,17755827934907510966,3485839780418942619,4734421314756321414,12817597554424553951,6967369155682460992,4734127847538695665,6302015485819031732,1603808459590015914,2157756513736792859,18125582261588398580,16075195456934744345,17590481681636203841,12904915961300193771,4299303021982326259,17735702283231601066,16073867074946692125,5899672583146246993,3725518258553610004,1921398895516132418,17373625251746930458,8439166693358506456,1007414314135507473,2905348625640657403,16077441211668833727,17749212871979299921,12793346347999786269,2168684300564558104,17429277126136902579,1220123379814022955,6577423839356191518,4689402050937494705,6577423804610598773,8608160170848076066,4265950338862880081,2976634237949449139,26485825848232015,1779227630086592792,10489423500030976631,12877231663895645022,14000401838278124726,3109664264795671336,1234883706517950946,6071047878790627505,13828218727609719,1230679794581352723,11604706780385848148,1346871009744171697,12759421205728004121,8437794200381100434,6994561572542851671,1230680855447019030,15356708143009973451,8881398780565401873,2699719142765839387,303763734]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_5 : LLN := [[w13,w0,w8,w3,w12,w120],[w172,w0,w8,w3,w12],[w0,w84,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_5 : r5 true s24_T 6 s24_d_6_5 := dy0 (nl := 289) (nx := s24_x_5) (jx0 s24_P 92 [1265830169481936897,10455422918222330347,361763546857021105,17875313784812079166,12444604647927169565,14203784569853960187,2242235530009639852,526359503720885766,16127986175446044167,1824484625819238193,9509273]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6 : LLN := ((s24_d_6_0 ++ (s24_d_6_1 ++ s24_d_6_2)) ++ (s24_d_6_3 ++ (s24_d_6_4 ++ s24_d_6_5)))
theorem s24_l_6 : r5 true s24_T 6 s24_d_6 := (r7 (r7 s24_l_6_0 (r7 s24_l_6_1 s24_l_6_2)) (r7 s24_l_6_3 (r7 s24_l_6_4 s24_l_6_5)))
def s24_x_6 := p9 s24_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_6 : 190 = s24_d_6.length := by decide +kernel
def s24_d_7_0 : LLN := [[w4,w0,w8,w3,w12,w41],[w0,w8,w10,w3,w12,w41],[w5,w0,w8,w3,w12,w41],[w30,w0,w8,w3,w12,w41],[w26,w0,w8,w3,w12,w41],[w0,w8,w3,w31,w12,w41],[w11,w0,w8,w3,w12,w41],[w71,w0,w8,w3,w12,w41],[w0,w8,w3,w12,w35,w41],[w28,w0,w8,w3,w12,w41],[w0,w8,w3,w12,w80],[w102,w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7_0 : r5 true s24_T 7 s24_d_7_0 := dy0 (nl := 190) (nx := s24_x_6) (jx0 s24_P 803 [10198470387092686979,2667336255603311427,590481747532527480,36029362347192368,1143003510893325608,1081569851849097250,4378263086441226,15785014372828487022,16167250452896402394,18015167040200946,12293789526665478160,3458914274508472476,3545527043078492040,6161051247425422385,3495863152580616323,9249267869408034864,4196705178020483037,12915673217095573467,987148338447539213,814870080914458686,8093043426076856324,17507146451961008240,2592421090512807136,565949223039924178,4345841941738293680,4833228003582680968,3473779475604872016,847725668134912,4194758222702608392,7796681601345404780,3317379443433310640,16163974179923689677,4541386904093840628,15899711840805924359,62112356883105855,22588435604824219,9477880255369736311,3760506740995757048,9922842062090563352,589988058179335031,2315586553110659,12824597678010630152,700785564230853563,9291097046943216571,14118785604714019632,4908361052171012096,17861369582526595152,11724789565526368385,7112905685736336927,4658376392627126315,17429196579074359326,4905616464804790243,16437577198254239492,12682786559637783569,8102063820496961545,6850276707724969040,4632074335897456915,3495731264881103184,307379698814677744,5697071489933640772,307392971343789779,4684166942764056593,578712687573237806,10877693956549713673,11166950812704701039,716889942153657199,9576088717990646759,11468961880010162304,11065707061503313651,2321]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_d_7_1 : LLN := [[w0,w50,w8,w3,w12,w41],[w0,w8,w3,w6,w12,w41],[w7,w0,w8,w3,w12,w41],[w51,w0,w8,w3,w12,w41],[w0,w8,w3,w12,w37,w41],[w0,w8,w3,w37,w41],[w19,w0,w8,w3,w12,w41],[w38,w0,w8,w3,w41],[w0,w8,w3,w12,w25,w41],[w13,w0,w8,w3,w12,w41],[w0,w8,w3,w12,w120],[w104,w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7_1 : r5 true s24_T 7 s24_d_7_1 := dy0 (nl := 190) (nx := s24_x_6) (jx0 s24_P 763 [10335733604663086978,7124029345870901375,12920796478943919439,5702294948493074608,3116688301608019956,4926076736053908895,9002897035238515979,7228038255331278677,11460296143900030287,795838270179254455,3251048659494795250,4567202871405247247,9930165390818661370,12811824906019473823,9171567030866519799,5977454501285554165,11499938028625327151,14391166626698082810,18275549232569983729,17422099702267825129,5526400465169075111,8871055283224818972,10348992721422785659,14263796272140862706,12766525282761503771,5888218078134986737,11670303695023831762,2427922193350507807,2518725143868155999,10311845665249293103,1955155050899839729,5400408706937696027,481751149018018226,7809051487606648582,4666117527432590671,12627096886104251222,4567000843602351449,13891176041881711094,5723353006483043763,648377428282917621,6408838391075671820,13117968349459602236,13093027547386176245,4702965524827091909,1270314235365692481,2180743982005331441,1459519515663617601,1289701947505253295,8165329882029757505,8212916427397157233,10086084807292019194,12317819600356985329,12614997010065069124,5627299517621570332,1257895252405522448,8174404584745507057,11606309106178302801,4702959292584501521,1233809350049521988,2447108090892974564,11029247284411102015,2953410801875662585,11791437095006803343,1225402690302030755,3097807126020100353,17501472973310215211,8003228870029468108,8174403989040009489,2806043288593830225,8148441167883333905,5060421152981194519,18347490135275488276,1460325251565241914,9308449024462885956,10996551933317724315,17631511140786434791,502703281343428962,16669328315360711143,11597302814283068755,1058487682607407856,16965892881044242177,66166323204424433]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_d_7 : LLN := (s24_d_7_0 ++ s24_d_7_1)
theorem s24_l_7 : r5 true s24_T 7 s24_d_7 := (r7 s24_l_7_0 s24_l_7_1)
def s24_x_7 := p9 s24_d_7
theorem s24_n_7 : 24 = s24_d_7.length := rfl
def s24_d_8 : LLN := [[w0,w8,w3,w12,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : r5 true s24_T 8 s24_d_8 := dy0 (nl := 24) (nx := s24_x_7) (jx0 s24_P 46 [1152144343658434028,17688502667247095626,17442236646043790768,1100416929829228466,5137997427440438495,5]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := r9 s24_B s24_l_8 (by decide +kernel)

def s25_T : Nat := 6221250105250828802
def s25_R : LN := [0,1,2,3,4]
def s25_E : L3 := [(0,0,1),(1,1,3),(2,1,5),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s25_B : f6 s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List d5 := [(18374966859414961920,6,[0,1,4,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ s ∈ s25_Z, d6 true s25_R s25_T s := rk0 (yq0 (w := 8) s25_B s9_B s9_L (by decide +kernel)) zNil
def s25_C : List (Nat × L3) := [(0,[])]
def s25_t : Tabs := (s25_C.map (pk0 true s25_Z),[],[],[1,9,12,14,17,18,20,26],[0,2,3,4,5,6,8,10,11,16,19,21])
def s25_PM : LN := [2,512,4096,16384,131072,262144,1048576,67108864]
def s25_QM : LN := [1,4,8,16,32,64,256,1024,2048,65536,524288,2097152]
def s25_C16 := p9 s25_t.cuts
def s25_K16 := p9 (s25_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : py0 true s25_R s25_T s25_E s25_t 1 1 4095 8 12 4096 (ofL [281543712968705,16781313]) (ofL [1152921504606846975,68719476735]) s25_PM s25_QM s25_C16 s25_K16 := ry0 s25_B (mk0 s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_P : LLN := [[0]]
def s25_d_6 : LLN := [[w0,w8,w3,w12,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : r5 true s25_T 6 s25_d_6 := dy0 (nl := 0) (nx := []) (jx0 s25_P 2 [135136]) s25_cfg (r6 true s25_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := r9 s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 2022147088205224976
def s26_R : LN := [0,1,2,3]
def s26_E : L3 := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : f6 s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List d5 := [(6148914691236517205,4,[1,3,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_Z_ok : ∀ s ∈ s26_Z, d6 true s26_R s26_T s := rk0 (yq0 (w := 0) s26_B s0_B s0_L (by decide +kernel)) zNil
def s26_C : List (Nat × L3) := [(0,[])]
def s26_t : Tabs := (s26_C.map (pk0 true s26_Z),[],[],[4,10,11,12],[0,2,3,5,6,8,9,13,14,15])
def s26_PM : LN := [16,1024,2048,4096]
def s26_QM : LN := [1,4,8,32,64,256,512,8192,16384,32768]
def s26_C16 := p9 s26_t.cuts
def s26_K16 := p9 (s26_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : py0 true s26_R s26_T s26_E s26_t 1 1 1023 4 10 1024 1074791425 1099511627775 s26_PM s26_QM s26_C16 s26_K16 := ry0 s26_B (mk0 s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_P : LLN := [[0]]
def s26_d_4 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : r5 true s26_T 4 s26_d_4 := dy0 (nl := 0) (nx := []) (jx0 s26_P 2 [1504]) s26_cfg (r6 true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := r9 s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 6053493218115474434
def s27_R : LN := [0,1,2,3]
def s27_E : L3 := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : f6 s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List d5 := [(3689348814741910323,5,[2,3,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_Z_ok : ∀ s ∈ s27_Z, d6 true s27_R s27_T s := rk0 (yq0 (w := 0) s27_B s13_B s13_L (by decide +kernel)) zNil
def s27_C : List (Nat × L3) := [(0,[])]
def s27_t : Tabs := (s27_C.map (pk0 true s27_Z),[],[],[1,10,12,14],[0,3,5,6,8,9,15])
def s27_PM : LN := [2,1024,4096,16384]
def s27_QM : LN := [1,8,32,64,256,512,32768]
def s27_C16 := p9 s27_t.cuts
def s27_K16 := p9 (s27_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : py0 true s27_R s27_T s27_E s27_t 1 1 127 4 7 128 2113665 268435455 s27_PM s27_QM s27_C16 s27_K16 := ry0 s27_B (mk0 s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_P : LLN := [[0]]
def s27_d_5 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : r5 true s27_T 5 s27_d_5 := dy0 (nl := 0) (nx := []) (jx0 s27_P 2 [49120]) s27_cfg (r6 true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := r9 s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 5017930964486276512
def s28_R : LN := [0,1,2,3,4]
def s28_E : L3 := [(0,4,5),(1,12,14),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : f6 s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List d5 := [(18446462603027742720,7,[1,2,3,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_Z_ok : ∀ s ∈ s28_Z, d6 true s28_R s28_T s := rk0 (yq0 (w := 16) s28_B s7_B s7_L (by decide +kernel)) zNil
def s28_C : List (Nat × L3) := [(0,[])]
def s28_t : Tabs := (s28_C.map (pk0 true s28_Z),[],[],[5,14,16,17,23,24,30],[0,1,4,12,13,19,22,25,28])
def s28_PM : LN := [32,16384,65536,131072,8388608,16777216,1073741824]
def s28_QM : LN := [1,2,16,4096,8192,524288,4194304,33554432,268435456]
def s28_C16 := p9 s28_t.cuts
def s28_K16 := p9 (s28_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : py0 true s28_R s28_T s28_E s28_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s28_PM s28_QM s28_C16 s28_K16 := ry0 s28_B (mk0 s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_P : LLN := [[0]]
def s28_d_7 : LLN := [[w0,w8,w3,w12,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : r5 true s28_T 7 s28_d_7 := dy0 (nl := 0) (nx := []) (jx0 s28_P 2 [118752]) s28_cfg (r6 true s28_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := r9 s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 2238323168904224528
def s29_R : LN := [0,1,2,3]
def s29_E : L3 := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : f6 s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List d5 := [(6148914691236517205,3,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_Z_ok : ∀ s ∈ s29_Z, d6 true s29_R s29_T s := rk0 (yq0 (w := 0) s29_B s6_B s6_L (by decide +kernel)) zNil
def s29_C : List (Nat × L3) := [(0,[])]
def s29_t : Tabs := (s29_C.map (pk0 true s29_Z),[],[],[4,8,9,12],[0,5,6,13,14])
def s29_PM : LN := [16,256,512,4096]
def s29_QM : LN := [1,32,64,8192,16384]
def s29_C16 := p9 s29_t.cuts
def s29_K16 := p9 (s29_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : py0 true s29_R s29_T s29_E s29_t 1 1 31 4 5 32 33825 1048575 s29_PM s29_QM s29_C16 s29_K16 := ry0 s29_B (mk0 s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_P : LLN := [[0]]
def s29_d_3 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : r5 true s29_T 3 s29_d_3 := dy0 (nl := 0) (nx := []) (jx0 s29_P 1 [0]) s29_cfg (r6 true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := r9 s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 6138499958182008112
def s30_R : LN := [0,1,2,3]
def s30_E : L3 := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : f6 s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List d5 := [(3689348814741910323,3,[0,3,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ s ∈ s30_Z, d6 true s30_R s30_T s := rk0 (yq0 (w := 0) s30_B s6_B s6_L (by decide +kernel)) zNil
def s30_C : List (Nat × L3) := [(0,[])]
def s30_t : Tabs := (s30_C.map (pk0 true s30_Z),[],[],[4,5,8,12],[0,6,9,13])
def s30_PM : LN := [16,32,256,4096]
def s30_QM : LN := [1,64,512,8192]
def s30_C16 := p9 s30_t.cuts
def s30_K16 := p9 (s30_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : py0 true s30_R s30_T s30_E s30_t 1 1 15 4 4 16 4369 65535 s30_PM s30_QM s30_C16 s30_K16 := ry0 s30_B (mk0 s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_P : LLN := [[0]]
def s30_d_3 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : r5 true s30_T 3 s30_d_3 := dy0 (nl := 0) (nx := []) (jx0 s30_P 1 [0]) s30_cfg (r6 true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := r9 s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 6579859456275798864
def s31_R : LN := [0,1,2,3]
def s31_E : L3 := [(0,4,5),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : f6 s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List d5 := [(18374966859414961920,4,[1,0,2],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_Z_ok : ∀ s ∈ s31_Z, d6 true s31_R s31_T s := rk0 (yq0 (w := 8) s31_B s2_B s2_L (by decide +kernel)) zNil
def s31_C : List (Nat × L3) := [(0,[])]
def s31_t : Tabs := (s31_C.map (pk0 true s31_Z),[],[],[4,8,11],[0,3,5,10,15])
def s31_PM : LN := [16,256,2048]
def s31_QM : LN := [1,8,32,1024,32768]
def s31_C16 := p9 s31_t.cuts
def s31_K16 := p9 (s31_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : py0 true s31_R s31_T s31_E s31_t 1 1 31 3 5 32 1057 32767 s31_PM s31_QM s31_C16 s31_K16 := ry0 s31_B (mk0 s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_P : LLN := [[0]]
def s31_d_4 : LLN := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : r5 true s31_T 4 s31_d_4 := dy0 (nl := 0) (nx := []) (jx0 s31_P 2 [1504]) s31_cfg (r6 true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := r9 s31_B s31_l_4 (by decide +kernel)

def stop_T : Nat := 6153136880044408866
def stop_R : LN := [0,1,2,3,4,5]
def stop_E : L3 := [(0,0,1),(1,1,3),(2,16,20),(3,1,9),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : f6 stop_T stop_R stop_E = true := by decide +kernel
def stop_Z : List d5 := [(18446462603027742720,9,[1,5,2,3,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, d6 true stop_R stop_T s := rk0 (yq0 (w := 16) stop_B s12_B s12_L (by decide +kernel)) zNil
def stop_C : List (Nat × L3) := [(0,[])]
def stop_t : Tabs := (stop_C.map (pk0 true stop_Z),[],[],[1,16,22,24,30,37,38,40,56],[0,3,6,8,9,20,23,28,33,39,45,48,57])
def stop_PM : LN := [2,65536,4194304,16777216,1073741824,137438953472,274877906944,1099511627776,72057594037927936]
def stop_QM : LN := [1,8,64,256,512,1048576,8388608,268435456,8589934592,549755813888,35184372088832,281474976710656,144115188075855872]
def stop_C16 := p9 stop_t.cuts
def stop_K16 := p9 (stop_t.kws.map cz0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : py0 true stop_R stop_T stop_E stop_t 1 1 8191 9 13 8192 (ofL [4504149450301441,17594333790240]) (ofL [1152921504606846975,144115188075855871]) stop_PM stop_QM stop_C16 stop_K16 := ry0 stop_B (mk0 stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_P : LLN := [[0]]
def stop_d_9 : LLN := [[w0,w8,w3,w12,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : r5 true stop_T 9 stop_d_9 := dy0 (nl := 0) (nx := []) (jx0 stop_P 2 [208864]) stop_cfg (r6 true stop_T 8) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := r9 stop_B stop_l_9 (by decide +kernel)

def lr_T : Nat := 6153136880044408866
def lr_Z : List d5 := [(3472328296227680304,4,[3,5,0],false),(4222189076152335,6,[5,0,1,4],false),(14355442858917939,4,[5,4,2,0],false),(3689292520605548544,7,[2,5,0,3],true),(17361641477096079360,4,[0,1,3],false),(67555025218437360,5,[1,4,5,0],false),(217020518514230019,6,[5,0,3,4],false),(18446462598732840960,5,[0,2,1,3],false),(281470681743360,5,[0,2,1,3],false),(6148914691236517205,6,[2,3,1,4,5],false),(1229782938247303441,4,[2,4,5,3],false),(71777214294589695,9,[5,1,0,2,4],false),(17361641481138401520,7,[0,3,1,4,5],false),(4042322160,5,[3,1,0,4],false),(361700864190383365,4,[1,3,5,4],false),(56294136361779,6,[3,2,5,0],false),(3689348813882916864,4,[0,2,3],false),(16557098929935,6,[0,1,3,5],false),(3689348814741910323,8,[3,2,5,0,4],false),(17361376567555522560,6,[0,3,5,1],false),(252645135,4,[1,3,0,4],false),(18446462603027742720,9,[1,5,2,3,0],true),(1095216660735,6,[1,2,5,0],false),(858993459,4,[3,2,4,0],false),(16711935,5,[1,2,0,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_Z_ok : ∀ s ∈ lr_Z, d6 true stop_R stop_T s := rk0 (yq0 (w := 4) stop_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s14_B s14_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s15_B s15_L (by decide +kernel)) (rk0 (yq0 (w := 16) stop_B s7_B s7_L (by decide +kernel)) (rk0 (yq0 (w := 36) stop_B s1_B s1_L (by decide +kernel)) (rk0 (yq0 (w := 4) stop_B s16_B s16_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s14_B s14_L (by decide +kernel)) (rk0 (yq0 (w := 48) stop_B s17_B s17_L (by decide +kernel)) (rk0 (yq0 (w := 32) stop_B s17_B s17_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s22_B s22_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s18_B s18_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s24_B s24_L (by decide +kernel)) (rk0 (yq0 (w := 4) stop_B s25_B s25_L (by decide +kernel)) (rk0 (yq0 (w := 4) stop_B s26_B s26_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s19_B s19_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s23_B s23_L (by decide +kernel)) (rk0 (yq0 (w := 32) stop_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s27_B s27_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s28_B s28_L (by decide +kernel)) (rk0 (yq0 (w := 20) stop_B s9_B s9_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s29_B s29_L (by decide +kernel)) (rk0 (yq0 (w := 16) stop_B s12_B s12_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s23_B s23_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s30_B s30_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s31_B s31_L (by decide +kernel)) zNil))))))))))))))))))))))))
set_option maxRecDepth 16384 in
def lr_C : List (Nat × L3) := [(0,[(1,1,2),(0,3,0)]),(1,[(1,0,1),(0,4,2)]),(2,[]),(3,[(0,2,3),(1,4,0)]),(3,[(1,0,3),(0,4,2)]),(4,[(1,1,2)]),(5,[(1,1,3)]),(6,[(1,0,1),(0,4,2)]),(7,[(1,2,3)]),(8,[(1,2,3)]),(3,[(0,2,3)]),(6,[(0,1,2)]),(6,[(1,0,1)]),(3,[(1,1,2),(0,4,3)]),(9,[(1,1,2)]),(10,[]),(3,[(0,2,3),(1,4,1)]),(11,[(1,1,2),(0,1,2)]),(3,[(0,2,3),(0,1,3)]),(6,[(3,1,2)]),(12,[(1,1,2),(1,0,2)]),(3,[(1,0,1),(0,4,2)]),(1,[(0,0,2)]),(13,[(0,0,2),(1,4,1)]),(3,[(0,1,3),(1,4,0)]),(3,[(1,1,3),(0,4,2)]),(3,[(1,0,2),(0,4,3)]),(12,[(1,1,2),(1,0,4)]),(5,[]),(14,[(1,0,1)]),(3,[(2,2,3),(0,2,3)]),(3,[(3,2,3),(0,2,3)]),(15,[(0,0,3),(3,4,2)]),(12,[(1,0,4)]),(9,[(1,0,4)]),(8,[(0,0,1)]),(16,[(2,1,2)]),(17,[(1,1,2),(1,1,3)]),(1,[(2,0,2)]),(3,[(1,0,1)]),(6,[]),(13,[(1,0,1)]),(6,[(0,0,2)]),(3,[(0,1,3),(1,0,1)]),(16,[]),(13,[]),(1,[]),(6,[(0,0,1)]),(1,[(1,0,1)]),(18,[(1,2,3),(0,5,0)]),(11,[(1,0,2),(0,5,1)]),(11,[(0,1,2),(1,5,3)]),(12,[(1,1,2)]),(11,[(1,0,1),(0,1,2)]),(11,[(0,1,2),(1,5,0)]),(3,[(1,0,1),(0,4,3)]),(11,[(0,0,1),(1,5,3)]),(12,[]),(17,[(1,1,2)]),(17,[]),(19,[]),(19,[(1,0,2)]),(8,[]),(6,[(0,1,2),(3,4,0)]),(20,[(1,0,1)]),(12,[(0,0,2)]),(12,[(1,0,2)]),(11,[(1,1,2),(1,0,3)]),(21,[(0,2,4),(1,5,1)]),(21,[(0,2,4),(1,1,2)]),(11,[(1,0,2),(1,0,3)]),(11,[(0,1,2)]),(9,[]),(11,[(1,0,3),(0,5,2)]),(20,[]),(11,[(1,0,3),(2,5,1)]),(11,[(1,0,3)]),(3,[(0,1,2),(1,1,2)]),(22,[(1,1,3)]),(11,[(1,1,2)]),(18,[(0,2,3),(1,2,3)]),(11,[(1,1,2),(1,5,3)]),(11,[(1,1,3)]),(1,[(1,1,2)]),(18,[]),(11,[(0,0,1),(1,5,2)]),(3,[(1,0,2)]),(3,[(1,0,2),(0,4,1)]),(11,[]),(11,[(0,0,2),(1,1,3)]),(11,[(0,0,2),(1,5,1)]),(3,[(0,1,2),(1,4,3)]),(18,[(0,0,2),(1,5,3)]),(3,[(1,2,3)]),(3,[(1,0,3)]),(9,[(0,1,4),(1,5,2)]),(3,[(0,2,3),(1,2,3)]),(3,[(1,2,3),(0,4,1)]),(23,[]),(3,[(1,0,3),(0,4,1)]),(3,[(0,1,3),(1,4,2)]),(18,[(0,2,3)]),(21,[(1,0,4),(1,0,3)]),(3,[(0,1,2)]),(3,[(1,1,2)]),(11,[(1,1,3),(1,0,2)]),(18,[(1,2,3)]),(24,[]),(11,[(1,0,1),(1,5,2)]),(3,[(0,1,3)]),(11,[(1,1,2),(0,0,1)]),(3,[(1,1,3)]),(1,[(1,0,2)]),(11,[(1,1,2),(0,5,0)]),(21,[]),(14,[]),(6,[(0,0,1),(1,4,2)]),(18,[(1,2,3),(1,0,2)]),(18,[(1,0,2),(1,5,3)]),(6,[(0,1,2),(1,4,0)]),(6,[(1,1,2)]),(3,[(0,1,3),(1,1,3)]),(11,[(1,1,2),(1,2,3)]),(11,[(0,0,2),(1,1,2)]),(12,[(0,0,4)]),(21,[(0,1,4),(1,0,2)]),(11,[(1,1,2),(1,0,2)]),(21,[(0,2,4),(1,2,4)]),(21,[(1,0,2),(1,1,4)]),(21,[(0,2,4),(1,1,4)]),(21,[(0,2,4)]),(11,[(1,2,3),(1,0,2)]),(11,[(1,2,3),(1,0,1)]),(21,[(1,1,4),(0,1,4)]),(11,[(0,0,2),(1,0,2)]),(21,[(1,0,2)]),(21,[(1,0,3)]),(11,[(1,0,2),(1,0,1)]),(21,[(0,1,2),(1,1,4)]),(7,[]),(21,[(1,1,4),(0,5,2)]),(21,[(1,0,3),(1,0,1)]),(11,[(1,0,1)]),(11,[(0,0,1)]),(6,[(1,0,2)]),(11,[(1,0,1),(0,5,2)]),(21,[(0,1,2),(1,5,4)]),(21,[(1,0,4)]),(11,[(1,2,3)]),(11,[(0,0,2)]),(21,[(0,1,4)]),(11,[(1,0,2)]),(21,[(1,1,4)]),(21,[(1,0,1)]),(21,[(0,1,2)])]
def lr_cuts : List CutV := lr_C.map (pk0 true lr_Z)
def lr_cuts16 := p9 lr_cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_cuts_ok : ∀ c ∈ lr_cuts, CutP true stop_R stop_T c := mk0 lr_Z_ok (by decide +kernel)
def lr_ch4s : List Ch4D := [(5,3,17,49),(16,20,21,29),(16,48,18,19),(16,48,50,51),(5,9,1,33),(16,20,21,39),(1,33,37,39),(24,28,22,23),(16,20,22,52),(40,9,1,33),(5,6,22,19),(40,8,24,28),(16,48,56,57),(16,48,50,49),(16,20,17,49),(16,48,17,19),(16,20,21,52),(34,2,18,49),(22,52,50,51),(34,2,18,19),(16,48,17,25),(16,19,24,28),(16,19,17,49),(16,25,17,49),(40,25,17,33),(16,25,24,28),(16,20,18,19),(1,8,24,28),(5,6,22,23),(5,33,37,39),(34,33,37,39),(16,48,56,49),(16,48,56,52),(16,20,5,28),(5,13,37,33),(18,19,17,25),(24,28,30,31),(16,20,21,55),(18,19,17,49)]
def lr_ch4ms := p9 (lr_ch4s.map rb0)
def lr_perms : LLN := [[]]
def lr_MTs_m : LN := [1,16,22,37,40]
def lr_XTs_m : LN := [2,20,25,28,43,48,49,52]
def lr_PM_m : LN := [2,65536,4194304,137438953472,1099511627776]
def lr_QM_m : LN := [4,1048576,33554432,268435456,8796093022208,281474976710656,562949953421312,4503599627370496]
def lr_bp_m : kb0 := (255,256,4311810305,1099511627775,lr_PM_m,lr_QM_m)
def lr_MTs_f : LN := [1,16,17,18,21,22,24,30,37,38,40,42,50,53,56,60]
def lr_XTs_f : LN := [0,3,4,6,8,9,10,13,14,19,20,23,25,28,29,31,32,33,36,39,43,45,48,49,51,52,55,57,61]
def lr_PM_f : LN := [2,65536,131072,262144,2097152,4194304,16777216,1073741824,137438953472,274877906944,1099511627776,4398046511104,1125899906842624,9007199254740992,72057594037927936,1152921504606846976]
def lr_QM_f : LN := [1,8,16,64,256,512,1024,8192,16384,524288,1048576,8388608,33554432,268435456,536870912,2147483648,4294967296,8589934592,68719476736,549755813888,8796093022208,35184372088832,281474976710656,562949953421312,2251799813685248,4503599627370496,36028797018963968,144115188075855872,2305843009213693952]
def lr_bp_f : kb0 := (536870911,536870912,(ofL [288230376688582657,72057594172145664,18014398543036416,4503599635759104,1125899908939776,281474977234944,70368744308736,32768]),(ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,17592186044415]),lr_PM_f,lr_QM_f)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_cfg : CfgR lr_T stop_T stop_R lr_MTs_m lr_XTs_m lr_bp_m lr_MTs_f lr_XTs_f lr_bp_f lr_ch4s lr_cuts lr_perms 39 194 lr_ch4ms lr_cuts16 := mf0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lr_cuts_ok (by decide +kernel) rfl rfl
def lr_P : LLN := [[6,1,79,3,48,41,7,53,84,116,96,49,140,54,123,80],[51,50,85,86,101,59,145,119,42,63,127,143,118,78,55,52],[125,142,91,153,11,132,111,194,44,12,72,146,8,195,47,197],[56,144,198,121,141,19,128,148,201,206,207,88,129,133,150,202],[81,164,196,203,147,199,211,212,57,60,97,167,200,208,209,27],[174,46,9,224,226,31,43,204,205,231,83,36,117,137,210,223],[227,229,99,105,214,216,219,221,217,98,215,218,220,225,230,71],[175,62,213,233,74,228,222,2,239,66,234,235,236,237,240,241],[247,249,251,260,272,238,10,242,243,246,248,26,273,29,87,232],[107,139,163,40,61,245,68,250,252,253,263,267,268,269,270,271],[108,120,124,67,254,258,76,259,262,264,274,28,92,301,276,126],[130,131,181,65,244,18,75,255,261,265,286,290,291,299,300,303],[279,275,277,281,152,169,186,190,13,16,256,257,266,285,287,288],[289,292,293,90,302,304,307,280,282,283,278,100,135,149,159,165],[5,15,64,77,30,294,295,296,297,93,305,308,309,311,315,316],[320,106,109,115,154,161,176,180,183,184,189,39,17,69,70,73],[23,82,284,298,306,310,312,313,314,318,319]]
def lr_d_0_5 : LLN := [[w193,w0,w194,w3,w195,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_0_5 : fx0 0 lr_T 5 lr_d_0_5 := rf0 (nl_not := 0) (nl_bin := 0) (next_not := []) (next_bin := []) (nx_not := []) (nx_bin := []) (jx0 lr_P 0 []) lr_cfg (fun h => False.elim (Nat.lt_irrefl 0 h)) (fun _ => cx0 0 lr_T 4) rfl rfl rfl rfl (by decide +kernel)
def lr_x_0_5 := p9 lr_d_0_5
theorem lr_n_0_5 : 1 = lr_d_0_5.length := rfl
def lr_d_0_6 : LLN := [[w196,w193,w0,w8,w3,w195,w41],[w193,w0,w194,w3,w37,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_0_6 : fx0 0 lr_T 6 lr_d_0_6 := rf0 (nl_not := 0) (nl_bin := 1) (next_not := []) (next_bin := lr_d_0_5) (nx_not := []) (nx_bin := lr_x_0_5) (jx0 lr_P 2 [52428]) lr_cfg (fun h => False.elim (Nat.lt_irrefl 0 h)) (fun _ => lr_l_0_5) rfl lr_n_0_5 rfl rfl (by decide +kernel)
def lr_x_0_6 := p9 lr_d_0_6
theorem lr_n_0_6 : 2 = lr_d_0_6.length := rfl
def lr_d_0_7 : LLN := [[w196,w193,w0,w8,w3,w37,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_0_7 : fx0 0 lr_T 7 lr_d_0_7 := rf0 (nl_not := 0) (nl_bin := 2) (next_not := []) (next_bin := lr_d_0_6) (nx_not := []) (nx_bin := lr_x_0_6) (jx0 lr_P 2 [52269]) lr_cfg (fun h => False.elim (Nat.lt_irrefl 0 h)) (fun _ => lr_l_0_6) rfl lr_n_0_6 rfl rfl (by decide +kernel)
def lr_d_1_4 : LLN := [[w197,w10,w198,w37,w192],[w197,w10,w3,w37,w199],[w0,w194,w200,w186,w41],[w201,w0,w8,w202,w41],[w0,w194,w200,w202,w41],[w0,w8,w203,w202,w41],[w0,w204,w200,w202,w41],[w205,w206,w10,w3,w192],[w0,w194,w207,w200,w41],[w208,w0,w209,w200,w41],[w210,w0,w211,w200,w192],[w210,w0,w8,w212,w41],[w213,w197,w10,w37,w192],[w214,w197,w10,w3,w37],[w213,w215,w0,w37,w216],[w213,w197,w0,w37,w217],[w215,w197,w0,w3,w37],[w0,w194,w200,w25,w41],[w197,w0,w218,w3,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_4 : fx0 1 lr_T 4 lr_d_1_4 := rf0 (nl_not := 0) (nl_bin := 0) (next_not := []) (next_bin := []) (nx_not := []) (nx_bin := []) (jx0 lr_P 3 [233889999]) lr_cfg (fun _ => cx0 0 lr_T 4) (fun _ => cx0 1 lr_T 3) rfl rfl rfl rfl (by decide +kernel)
def lr_x_1_4 := p9 lr_d_1_4
theorem lr_n_1_4 : 19 = lr_d_1_4.length := rfl
def lr_d_1_5_0 : LLN := [[w205,w0,w10,w3,w41,w219],[w196,w0,w10,w3,w200,w41],[w205,w0,w3,w220,w41,w192],[w205,w0,w10,w202,w41,w192],[w210,w0,w10,w200,w41,w192],[w205,w0,w10,w3,w41,w199],[w221,w0,w10,w3,w200,w41],[w222,w0,w37,w41,w192,w223],[w193,w10,w198,w37,w192,w216],[w193,w10,w3,w37,w199,w216],[w221,w224,w10,w3,w37,w216],[w193,w10,w3,w37,w199,w225],[w221,w224,w10,w3,w37,w225],[w226,w3,w37,w41,w192,w223],[w227,w0,w37,w220,w41,w192],[w227,w0,w37,w41,w192,w223],[w205,w0,w228,w3,w41,w192],[w222,w0,w37,w41,w229,w217],[w226,w3,w37,w41,w229,w217],[w230,w0,w3,w37,w41,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_0 : fx0 1 lr_T 5 lr_d_1_5_0 := rf0 (nl_not := 1) (nl_bin := 19) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (jx0 lr_P 11 [13065737314603759711,728861]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_1 : LLN := [[w205,w0,w8,w186,w41,w219],[w196,w0,w8,w200,w186,w41],[w205,w0,w8,w202,w41,w219],[w210,w0,w8,w200,w41,w219],[w196,w0,w8,w200,w202,w41],[w227,w0,w37,w41,w229,w217],[w210,w0,w37,w41,w229,w217],[w210,w0,w37,w41,w192,w223],[w231,w0,w202,w41,w192,w229],[w210,w0,w232,w41,w192,w229],[w205,w0,w8,w202,w80,w192],[w210,w0,w8,w200,w80,w192],[w205,w0,w8,w202,w41,w233],[w210,w0,w8,w200,w41,w233],[w234,w0,w8,w200,w202,w41],[w222,w0,w37,w41,w199,w217],[w221,w0,w198,w37,w41,w217],[w222,w0,w37,w41,w192,w235],[w236,w0,w198,w37,w41,w192],[w222,w0,w37,w41,w199,w235]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_1 : fx0 1 lr_T 5 lr_d_1_5_1 := rf0 (nl_not := 1) (nl_bin := 19) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (jx0 lr_P 20 [6758847101361510159,17374691451991219420,242295442365344]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_2 : LLN := [[w221,w0,w198,w37,w41,w235],[w236,w0,w198,w37,w41,w199],[w237,w205,w0,w3,w41,w192],[w238,w205,w0,w10,w41,w192],[w239,w205,w0,w10,w3,w192],[w240,w0,w3,w37,w41,w192],[w240,w10,w3,w37,w41,w192],[w0,w194,w3,w200,w37,w41],[w201,w0,w8,w3,w200,w41],[w0,w194,w3,w200,w41],[w0,w8,w3,w200,w203,w41],[w210,w0,w209,w200,w41,w192],[w208,w210,w0,w8,w200,w41],[w224,w0,w194,w3,w195,w41],[w0,w194,w3,w37,w241,w41],[w213,w193,w10,w37,w192,w216],[w193,w10,w3,w37,w192,w242],[w243,w214,w10,w3,w37,w192],[w243,w214,w10,w3,w37],[w214,w193,w10,w3,w37,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_2 : fx0 1 lr_T 5 lr_d_1_5_2 := rf0 (nl_not := 1) (nl_bin := 19) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (jx0 lr_P 27 [17570265413701197253,17874682416920872000,5532689536777142285,17453953367764]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_3 : LLN := [[w214,w193,w10,w3,w37,w244],[w205,w0,w76,w3,w41,w192],[w238,w205,w0,w8,w80,w192],[w205,w0,w206,w8,w3,w192],[w245,w10,w3,w37,w41,w192],[w213,w214,w0,w37,w41,w217],[w213,w215,w0,w37,w41,w192],[w213,w193,w0,w37,w217,w216],[w193,w0,w3,w37,w242,w217],[w243,w214,w0,w3,w37,w217],[w243,w215,w0,w3,w37,w192],[w215,w193,w0,w3,w37,w216],[w0,w194,w3,w12,w200,w41],[w213,w214,w0,w8,w37,w216],[w213,w214,w0,w218,w37,w41],[w213,w214,w0,w8,w37,w244],[w213,w197,w0,w8,w37,w192],[w214,w197,w0,w8,w3,w37],[w243,w214,w0,w218,w3,w37],[w193,w0,w218,w3,w37,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_3 : fx0 1 lr_T 5 lr_d_1_5_3 := rf0 (nl_not := 1) (nl_bin := 19) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (jx0 lr_P 25 [12912367822175460861,17523262014209350384,18436627681951036336,202322368]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_4 : LLN := [[w193,w0,w218,w3,w37,w244]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_4 : fx0 1 lr_T 5 lr_d_1_5_4 := rf0 (nl_not := 1) (nl_bin := 19) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (jx0 lr_P 3 [790321]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5 : LLN := ((lr_d_1_5_0 ++ lr_d_1_5_1) ++ (lr_d_1_5_2 ++ (lr_d_1_5_3 ++ lr_d_1_5_4)))
theorem lr_l_1_5 : fx0 1 lr_T 5 lr_d_1_5 := (px0 (px0 lr_l_1_5_0 lr_l_1_5_1) (px0 lr_l_1_5_2 (px0 lr_l_1_5_3 lr_l_1_5_4)))
def lr_x_1_5 := p9 lr_d_1_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_1_5 : 81 = lr_d_1_5.length := by decide +kernel
def lr_d_1_6_0 : LLN := [[w193,w10,w3,w31,w37,w41,w192],[w246,w0,w10,w3,w37,w41,w192],[w193,w10,w3,w37,w41,w192,w229],[w196,w0,w10,w3,w37,w41,w229],[w205,w0,w10,w3,w37,w41,w192],[w205,w0,w10,w3,w41,w192,w229],[w205,w0,w10,w3,w200,w41,w192],[w205,w0,w10,w3,w41,w192],[w222,w0,w10,w37,w41,w192],[w221,w0,w10,w3,w37,w41,w192],[w221,w0,w10,w3,w37,w41,w199],[w193,w0,w3,w37,w41,w192,w223],[w193,w0,w10,w3,w195,w41,w192],[w193,w10,w3,w198,w37,w41,w192],[w193,w10,w198,w37,w41,w192],[w193,w10,w3,w37,w41,w192,w199],[w221,w224,w10,w3,w37,w41,w192],[w193,w10,w3,w37,w41,w199],[w221,w224,w10,w3,w37,w41,w199],[w193,w10,w3,w174,w37,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_0 : fx0 1 lr_T 6 lr_d_1_6_0 := rf0 (nl_not := 2) (nl_bin := 81) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (jx0 lr_P 88 [7278717316134667955,17637458500385983517,5508459037079981984,5722785729090504799,3475723646345066363,15271991367924227073,7776718032357813341,17297060567511953523,131151357699606465,60653]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_1 : LLN := [[w193,w10,w3,w37,w41,w192,w223],[w193,w10,w3,w37,w186,w41,w192],[w193,w10,w3,w37,w41,w192,w219],[w193,w10,w3,w37,w41,w192,w247],[w226,w10,w3,w37,w41,w192],[w248,w0,w3,w37,w41,w192],[w196,w0,w10,w3,w195,w37,w41],[w249,w0,w10,w3,w37,w41,w192],[w227,w0,w10,w195,w37,w41,w192],[w227,w0,w10,w37,w41,w192],[w250,w10,w3,w37,w41,w192,w247],[w250,w10,w3,w37,w41,w192],[w251,w0,w3,w37,w41,w192,w247],[w248,w0,w3,w12,w37,w41,w192],[w205,w0,w8,w3,w31,w41,w192],[w246,w0,w3,w37,w41,w192,w217],[w252,w0,w8,w3,w37,w41,w192],[w205,w253,w0,w8,w3,w41,w192],[w222,w0,w8,w37,w41,w192,w229],[w193,w0,w3,w37,w41,w229,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_1 : fx0 1 lr_T 6 lr_d_1_6_1 := rf0 (nl_not := 2) (nl_bin := 81) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (jx0 lr_P 62 [482291580233175887,12824763824070516599,4581847538091602656,13497195635436107014,8579013206136056670,17548263874904129167,6934898964981566514,177]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_2 : LLN := [[w205,w0,w8,w3,w254,w41,w192],[w205,w0,w3,w37,w41,w217],[w226,w8,w3,w37,w41,w192,w229],[w205,w0,w8,w3,w186,w41,w192],[w230,w0,w8,w3,w37,w41,w192],[w205,w0,w8,w3,w37,w41,w219],[w196,w0,w8,w3,w200,w37,w41],[w205,w0,w8,w3,w200,w41,w219],[w205,w0,w8,w3,w41,w219],[w196,w0,w8,w3,w200,w41],[w227,w0,w8,w37,w41,w192,w229],[w210,w0,w8,w37,w41,w192,w229],[w205,w0,w8,w202,w41,w192,w229],[w210,w0,w8,w200,w41,w192,w229],[w205,w0,w8,w3,w241,w41,w192],[w205,w0,w8,w3,w202,w41,w192],[w210,w0,w8,w3,w200,w41,w192],[w205,w0,w8,w202,w41,w192],[w210,w0,w8,w200,w202,w41,w192],[w210,w0,w8,w200,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_2 : fx0 1 lr_T 6 lr_d_1_6_2 := rf0 (nl_not := 2) (nl_bin := 81) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (jx0 lr_P 129 [13965409287566328271,4260374460563920212,17955638681598429487,11742226664354149956,7060737252944462909,5720118964935745341,9652293855782367565,2284155404415157791,15482350976260893523,14591565984910131665,5851480990409322749,2255552674601825855,4545044382966685272,3747240302892887894,17679002748709232207,14439847]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_3 : LLN := [[w205,w0,w8,w3,w41,w199],[w221,w0,w8,w3,w200,w41],[w222,w0,w8,w3,w37,w41,w199],[w222,w0,w8,w37,w41,w192,w199],[w221,w0,w8,w198,w37,w41,w192],[w222,w0,w8,w198,w37,w41,w199],[w222,w0,w8,w37,w41,w199],[w221,w0,w8,w198,w37,w41,w199],[w193,w0,w198,w37,w41,w192,w217],[w222,w224,w0,w37,w41,w192,w217],[w222,w0,w8,w37,w254,w41,w192],[w222,w0,w37,w41,w192,w217],[w222,w0,w8,w37,w41,w192,w247],[w193,w0,w3,w37,w41,w199,w217],[w221,w224,w0,w3,w37,w41,w217],[w193,w0,w3,w37,w41,w199,w235],[w221,w224,w0,w3,w37,w41,w235],[w236,w224,w0,w3,w37,w41,w199],[w193,w0,w8,w3,w195,w41,w219],[w196,w224,w0,w8,w3,w195,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_3 : fx0 1 lr_T 6 lr_d_1_6_3 := rf0 (nl_not := 2) (nl_bin := 81) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (jx0 lr_P 108 [2185330002552116485,4400566702373684253,2261637329797333477,3115861192575016030,992344371388169055,4446478915378036481,13501578059269418971,1167310655806353661,1225916141121112913,4324846884444115909,1235805163801660]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_4 : LLN := [[w255,w0,w8,w3,w37,w41,w192],[w227,w0,w8,w37,w254,w41,w192],[w226,w0,w3,w37,w41,w192,w217],[w227,w0,w37,w41,w192,w217],[w256,w0,w3,w37,w41,w192],[w196,w0,w8,w3,w37,w241,w41],[w227,w0,w8,w37,w241,w41,w192],[w227,w0,w8,w37,w41,w192,w247],[w250,w0,w8,w3,w195,w41,w192],[w256,w0,w3,w12,w37,w41,w192],[w257,w193,w3,w37,w41,w192],[w213,w193,w10,w37,w41,w192],[w258,w193,w10,w3,w41,w192],[w243,w193,w10,w3,w37,w192],[w214,w193,w10,w3,w37,w41,w192],[w214,w193,w10,w3,w37,w41],[w259,w0,w8,w12,w41,w229],[w0,w194,w3,w37,w41,w229],[w238,w205,w0,w8,w41,w192,w229],[w260,w205,w0,w8,w3,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_4 : fx0 1 lr_T 6 lr_d_1_6_4 := rf0 (nl_not := 2) (nl_bin := 81) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (jx0 lr_P 104 [12826212223742447667,14119664110374838189,17811189777985946613,2446920199384809741,5840596353317297215,8525163839148445559,13242258351740817631,8426443120492087154,4897408901262540383,4565327287481781599,13708761824258397177,2097935208039073013,17730917413488286591,119900]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_5 : LLN := [[w261,w205,w0,w8,w3,w41,w192],[w238,w205,w0,w8,w41,w192],[w239,w205,w0,w8,w3,w192],[w262,w205,w0,w8,w3,w41,w192],[w245,w0,w8,w3,w37,w41,w192],[w261,w193,w3,w37,w41,w192,w217],[w213,w193,w0,w37,w41,w192,w217],[w258,w193,w0,w3,w41,w192,w217],[w243,w193,w0,w3,w37,w192,w217],[w214,w193,w0,w3,w37,w41,w217],[w215,w193,w0,w3,w37,w41,w192],[w263,w0,w8,w3,w37,w41,w192],[w264,w0,w8,w3,w37,w41,w192],[w224,w0,w194,w3,w37,w41,w192],[w0,w194,w3,w37,w254,w41,w192],[w0,w194,w3,w195,w37,w41],[w0,w194,w3,w12,w37,w41,w229],[w213,w214,w0,w8,w37,w41,w192],[w213,w214,w0,w8,w37,w41],[w213,w193,w0,w8,w37,w192,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_5 : fx0 1 lr_T 6 lr_d_1_6_5 := rf0 (nl_not := 2) (nl_bin := 81) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (jx0 lr_P 102 [8211528190424042623,719308329468883535,2113694897381115205,12029256501598405076,18189958573949784287,13185817591623972228,2260744275109543775,17379645988170911573,6120465332045819274,14939846580020490753,10249926996263220406,428598908679303583,17325325962944377199,3623243574]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_6 : LLN := [[w193,w0,w8,w3,w37,w192,w242],[w243,w214,w0,w8,w3,w37,w192],[w243,w214,w0,w8,w3,w37],[w214,w193,w0,w8,w3,w37,w216],[w214,w193,w0,w218,w3,w37,w41],[w214,w193,w0,w8,w3,w37,w244],[w265,w0,w194,w3,w37,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_6 : fx0 1 lr_T 6 lr_d_1_6_6 := rf0 (nl_not := 2) (nl_bin := 81) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (jx0 lr_P 40 [17347144235638697776,17487836890688450650,17488238351859496852,2265281975588155669,8009355030309433711,3236254312011508]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6 : LLN := ((lr_d_1_6_0 ++ (lr_d_1_6_1 ++ lr_d_1_6_2)) ++ ((lr_d_1_6_3 ++ lr_d_1_6_4) ++ (lr_d_1_6_5 ++ lr_d_1_6_6)))
theorem lr_l_1_6 : fx0 1 lr_T 6 lr_d_1_6 := (px0 (px0 lr_l_1_6_0 (px0 lr_l_1_6_1 lr_l_1_6_2)) (px0 (px0 lr_l_1_6_3 lr_l_1_6_4) (px0 lr_l_1_6_5 lr_l_1_6_6)))
def lr_x_0_7 := p9 lr_d_0_7
theorem lr_n_0_7 : 1 = lr_d_0_7.length := rfl
def lr_x_1_6 := p9 lr_d_1_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_1_6 : 127 = lr_d_1_6.length := by decide +kernel
def lr_d_1_7_0 : LLN := [[w196,w0,w8,w10,w3,w12,w41,w229],[w193,w0,w10,w3,w37,w41,w192],[w193,w224,w10,w3,w37,w41,w192],[w193,w10,w3,w37,w41,w192],[w196,w0,w10,w3,w37,w41,w192],[w248,w0,w8,w3,w12,w41,w192],[w196,w26,w0,w8,w12,w41,w229],[w193,w0,w8,w3,w31,w37,w41,w192],[w246,w0,w8,w3,w37,w41,w192],[w193,w0,w8,w3,w37,w41,w192,w229],[w196,w0,w8,w3,w37,w41,w229],[w205,w0,w8,w3,w37,w41,w192,w229],[w205,w0,w8,w3,w37,w41,w192],[w205,w0,w8,w3,w200,w41,w192,w229],[w205,w0,w8,w3,w41,w192,w229],[w205,w0,w8,w3,w200,w41,w192],[w205,w0,w8,w3,w41,w192],[w193,w0,w8,w3,w198,w37,w41,w192],[w222,w224,w0,w8,w3,w37,w41,w192],[w193,w0,w8,w198,w37,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_0 : fx0 1 lr_T 7 lr_d_1_7_0 := rf0 (nl_not := 1) (nl_bin := 127) (next_not := lr_d_0_7) (next_bin := lr_d_1_6) (nx_not := lr_x_0_7) (nx_bin := lr_x_1_6) (jx0 lr_P 448 [231914406126400721,850172082092246791,13166009017416670607,17037327247260506352,1256786252167067628,17830279455382009520,7776728038350982961,808942250954683039,6704579973746390175,7778550781643000587,13632203317041916683,432815058562584800,12835906739466537681,1351430795542836295,13379913090619998976,18099776655489723122,13462877494853762272,4581275402887706101,22521759656850185,18023173716346995563,6125473794179885959,2270930282549020799,1590924011938843485,16425769525961248173,1166517306315987885,3819057995732829254,17689296681176466691,17460262581676887283,6990436289092044243,17313178702056640980,5521684068073337961,2108811556575311647,14043457239136421149,5836753298387914804,17502480141812625425,8427753281615664397,14514896354419233871,6606606863210752756,69057163623254772,16281854901694635997,1100286733290835796,14144767692255281616,17525391536873997060,3100727861798726537,1154899746863712055,4754146587309441303,15074646352567]) lr_cfg (fun _ => lr_l_0_7) (fun _ => lr_l_1_6) lr_n_0_7 lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_1 : LLN := [[w222,w224,w0,w8,w198,w37,w41,w192],[w222,w224,w0,w8,w37,w41,w192],[w222,w0,w8,w37,w41,w192],[w193,w0,w8,w3,w37,w41,w192,w199],[w221,w224,w0,w8,w3,w37,w41,w192],[w193,w0,w8,w3,w37,w41,w199],[w221,w224,w0,w8,w3,w37,w41,w199],[w221,w0,w8,w3,w37,w41,w192],[w221,w0,w8,w3,w37,w41,w199],[w193,w0,w8,w3,w37,w254,w41,w192],[w193,w224,w0,w3,w37,w41,w192,w217],[w193,w0,w3,w37,w41,w192,w217],[w193,w0,w8,w3,w37,w186,w41,w192],[w193,w0,w8,w3,w37,w41,w192,w219],[w196,w224,w0,w8,w3,w37,w41,w192],[w193,w0,w8,w3,w195,w41,w192],[w193,w0,w8,w3,w37,w41,w192,w247],[w196,w0,w8,w3,w37,w254,w41,w192],[w226,w0,w8,w3,w37,w41,w192],[w266,w0,w8,w3,w37,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_1 : fx0 1 lr_T 7 lr_d_1_7_1 := rf0 (nl_not := 1) (nl_bin := 127) (next_not := lr_d_0_7) (next_bin := lr_d_1_6) (nx_not := lr_x_0_7) (nx_bin := lr_x_1_6) (jx0 lr_P 391 [12878975275474919219,9940208998617051958,17835644991995370359,6857710439551946676,5996487613500349279,1093085307317496683,7729856859103719284,17715857462427114459,17518738737206319897,17298344533025718022,1653717482039046122,8102032285776442309,18023318790259962112,1158486300205168449,6012236180920199920,18366312560722748,4340425246102194625,5316996702765599172,4689374237285168068,4882962596313035008,14541137232439559324,16095038840850596937,8001725493797925152,3715243807556311024,1481420435936673539,811208198544072449,1726516746733615167,17368748648050854749,13415959059525324018,13166829653262177526,375230266626722487,15057119006798729301,6435452369245658453,75432197372448015,3458882367835436210,16069959161245798407,18095377503319670272,12823936938193873684,8142634574468385559,12709029809170724608,921416]) lr_cfg (fun _ => lr_l_0_7) (fun _ => lr_l_1_6) lr_n_0_7 lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_2 : LLN := [[w196,w0,w8,w3,w195,w37,w41],[w249,w0,w8,w3,w37,w41,w192],[w227,w0,w8,w195,w37,w41,w192],[w227,w0,w8,w37,w41,w192],[w250,w0,w8,w3,w37,w41,w192,w247],[w250,w0,w8,w3,w37,w41,w192],[w256,w0,w8,w3,w12,w41,w192],[w259,w0,w8,w12,w41,w192],[w0,w8,w194,w3,w12,w41,w229],[w261,w193,w8,w3,w37,w41,w192],[w213,w193,w0,w8,w37,w41,w192],[w258,w193,w0,w8,w3,w41,w192],[w243,w193,w0,w8,w3,w37,w192],[w214,w193,w0,w8,w3,w37,w41,w192],[w214,w193,w0,w8,w3,w37,w41],[w0,w194,w3,w37,w41,w192],[w265,w0,w8,w194,w3,w12,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_2 : fx0 1 lr_T 7 lr_d_1_7_2 := rf0 (nl_not := 1) (nl_bin := 127) (next_not := lr_d_0_7) (next_bin := lr_d_1_6) (nx_not := lr_x_0_7) (nx_bin := lr_x_1_6) (jx0 lr_P 393 [7258343869982773067,17784457597924995391,220196639341875093,14046745930811899984,6893679546523258357,5418763782149054272,1005804561146796863,13741991264914765301,6326078298860274686,12388183564212206827,17201093418532164879,10370486740134130864,17428946962701740887,1166440240202551169,17455718440866154256,18275397155496621889,1062867323840299386,11165567926853627905,3075413161933769611,12475783502873983778,9741254104129960738,8901285176035309887,12731494820425470968,18184155385938312325,9195044202558194417,17430973425284636027,14939160204962926861,6286689482665539250,4309711709331764983,17777750596588795575,8464412094543754552,3134363688844162511,9065476717815168782,508642561418592439,2250094157697596407,5872510978734375418,11480253740656357643,14942609119309547764,13616177036276102783,11469385447063384433,17707887839638692341,14126661317068617229,8970079886324839106,2450559355525744576,13784159747113624188,17329670138402456641,790101984781]) lr_cfg (fun _ => lr_l_0_7) (fun _ => lr_l_1_6) lr_n_0_7 lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7 : LLN := (lr_d_1_7_0 ++ (lr_d_1_7_1 ++ lr_d_1_7_2))
theorem lr_l_1_7 : fx0 1 lr_T 7 lr_d_1_7 := (px0 lr_l_1_7_0 (px0 lr_l_1_7_1 lr_l_1_7_2))
def lr_x_1_7 := p9 lr_d_1_7
theorem lr_n_1_7 : 57 = lr_d_1_7.length := rfl
def lr_d_1_8 : LLN := [[w196,w0,w8,w10,w3,w12,w41,w192],[w267,w0,w8,w3,w12,w41,w192],[w267,w0,w8,w3,w12,w41,w268],[w196,w26,w0,w8,w12,w41,w192],[w196,w0,w8,w3,w12,w41,w229],[w193,w224,w0,w8,w3,w37,w41,w192],[w193,w0,w8,w3,w37,w41,w192],[w196,w0,w8,w3,w37,w41,w192],[w266,w0,w8,w3,w12,w41,w192],[w0,w8,w194,w3,w12,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8 : fx0 1 lr_T 8 lr_d_1_8 := rf0 (nl_not := 0) (nl_bin := 57) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (jx0 lr_P 550 [1742612143206440961,2341760689742283504,8871572119249669164,2736737421166921407,1297602881075550252,2395931628656360196,6193527539376201884,11258471711447402952,12504160951159630546,14222352203038624196,4692786198494616351,16290646791286880176,5316980255742212017,3085700485347222171,11262051002194500654,17483631257640978884,12477797443416664644,12817849210266922528,10662367729944688567,8036594900555145503,14195285539381860085,12794664981589663688,3888878025366158037,6628319745483294655,9634425821942904767,12958133463394311164,3152845822249401,78549140760441712,12751779505743378283,8876545350779844415,17429128605878128395,3214135813780865,11958472303726473227,5716458856601940144,13029110331470803231,811204420077403606,7713376483594532622,10517789963614620427,3409419210150579051,2314986634045240310,5078938979859231356,4549242357042454848,3179335396509409786,2476888682284590190,1919312191642972868,17037265762682892427,12721274526445386907,10074006440779621048,16107975066367995803,12229733762099048560,18307002437425721150,2312332265737298546,13262586498902437666,2814171572735231225,10011961578697401935,68102376624950768,2734286003486335276,777116811707074]) lr_cfg (fun _ => cx0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_x_1_8 := p9 lr_d_1_8
theorem lr_n_1_8 : 10 = lr_d_1_8.length := rfl
def lr_d_1_9 : LLN := [[w196,w0,w8,w3,w12,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_9 : fx0 1 lr_T 9 lr_d_1_9 := rf0 (nl_not := 0) (nl_bin := 10) (next_not := []) (next_bin := lr_d_1_8) (nx_not := []) (nx_bin := lr_x_1_8) (jx0 lr_P 61 [11574719988245858842,15189551571179446319,13290952398525660068,2504807935912323033,8908788210233680539,7899192080428]) lr_cfg (fun _ => cx0 0 lr_T 9) (fun _ => lr_l_1_8) rfl lr_n_1_8 rfl rfl (by decide +kernel)
def lr_d_2_5_0 : LLN := [[w0,w10,w3,w200,w41,w219],[w0,w3,w200,w220,w41,w192],[w0,w10,w200,w202,w41,w192],[w0,w10,w3,w200,w41,w199],[w0,w198,w37,w41,w192,w223],[w224,w10,w198,w37,w192,w216],[w224,w10,w3,w37,w199,w216],[w224,w10,w3,w37,w199,w225],[w0,w3,w37,w269,w41,w223],[w270,w3,w37,w41,w192,w223],[w0,w37,w220,w271,w41,w192],[w0,w37,w271,w41,w192,w223],[w0,w3,w272,w37,w41,w229],[w0,w228,w3,w200,w41,w192],[w0,w228,w3,w200,w41,w229],[w0,w228,w3,w232,w41,w229],[w253,w0,w6,w232,w41,w229],[w0,w198,w37,w41,w229,w217],[w0,w3,w200,w254,w41,w217],[w0,w3,w37,w273,w41,w229]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_0 : fx0 2 lr_T 5 lr_d_2_5_0 := rf0 (nl_not := 81) (nl_bin := 0) (next_not := lr_d_1_5) (next_bin := []) (nx_not := lr_x_1_5) (nx_bin := []) (jx0 lr_P 125 [8138858156459344640,1094375842597830912,4680648516710768394,13976411823949657328,6245358488310257,5837262177656923133,513149794756271968,513182762961678592,8214213945441857792,14929673626611412992,372248577]) lr_cfg (fun _ => lr_l_1_5) (fun _ => cx0 2 lr_T 4) lr_n_1_5 rfl rfl rfl (by decide +kernel)
def lr_d_2_5_1 : LLN := [[w270,w3,w37,w41,w229,w217],[w0,w3,w37,w274,w41,w217],[w0,w8,w200,w186,w41,w219],[w0,w8,w200,w202,w41,w219],[w0,w37,w271,w41,w229,w217],[w0,w37,w202,w41,w229,w217],[w0,w37,w202,w41,w192,w223],[w0,w232,w202,w41,w192,w229],[w0,w200,w202,w41,w229,w217],[w0,w200,w202,w41,w192,w223],[w0,w8,w200,w202,w80,w192],[w0,w200,w202,w41,w192,w217],[w0,w8,w200,w202,w41,w233],[w0,w198,w37,w41,w199,w217],[w0,w198,w37,w41,w192,w235],[w0,w198,w37,w41,w199,w235],[w0,w3,w37,w275,w41,w217],[w0,w37,w241,w271,w41,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_1 : fx0 2 lr_T 5 lr_d_2_5_1 := rf0 (nl_not := 81) (nl_bin := 0) (next_not := lr_d_1_5) (next_bin := []) (nx_not := lr_x_1_5) (nx_bin := []) (jx0 lr_P 122 [4567506675124550671,1221302783522672903,805968428364134959,6979471120061754128,1171775101155216431,17424444595564776896,17366512940420698279,17366179951619920397,17322584737780674449,6079596087126896947,14196752571535978716,1208073422605673229,235]) lr_cfg (fun _ => lr_l_1_5) (fun _ => cx0 2 lr_T 4) lr_n_1_5 rfl rfl rfl (by decide +kernel)
def lr_d_2_5 : LLN := (lr_d_2_5_0 ++ lr_d_2_5_1)
theorem lr_l_2_5 : fx0 2 lr_T 5 lr_d_2_5 := (px0 lr_l_2_5_0 lr_l_2_5_1)
def lr_x_2_5 := p9 lr_d_2_5
theorem lr_n_2_5 : 38 = lr_d_2_5.length := rfl
def lr_d_2_6_0 : LLN := [[w224,w10,w3,w31,w37,w41,w192],[w0,w3,w31,w37,w41,w192,w223],[w0,w10,w3,w276,w37,w41,w192],[w0,w10,w3,w277,w37,w41,w192],[w253,w10,w3,w37,w41,w192,w229],[w0,w10,w3,w37,w278,w41,w192],[w224,w10,w3,w37,w41,w192,w229],[w0,w10,w3,w37,w41,w229,w219],[w0,w10,w3,w37,w41,w229,w247],[w0,w10,w3,w200,w37,w41,w192],[w0,w10,w3,w200,w41,w192,w229],[w0,w10,w3,w200,w41,w192],[w0,w10,w3,w37,w41,w192,w279],[w0,w10,w198,w37,w41,w192],[w0,w10,w3,w37,w41,w192,w199],[w0,w10,w3,w37,w41,w199],[w224,w0,w3,w37,w41,w192,w223],[w224,w0,w10,w3,w195,w41,w192],[w224,w10,w3,w198,w37,w41,w192],[w224,w10,w198,w37,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_0 : fx0 2 lr_T 6 lr_d_2_6_0 := rf0 (nl_not := 127) (nl_bin := 38) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (jx0 lr_P 224 [1179996338765443276,7714774820064522784,7134143883779245931,8140105763813064720,5548543592756217392,8601882091552779099,12344866517219618823,16162363602889801849,6866882227239777073,5498135161041339096,7368164636548424448,15815845238099349760,71130121872892672,14708475346959599932,2250758862714664825,1068994235066245901,1141061137118331184,13037923255301048307,45308061245926223]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_1 : LLN := [[w224,w10,w3,w37,w41,w192,w199],[w224,w10,w3,w37,w41,w199],[w224,w10,w3,w174,w37,w41,w192],[w224,w10,w3,w37,w41,w192,w223],[w224,w10,w3,w37,w186,w41,w192],[w224,w10,w3,w37,w41,w192,w219],[w224,w10,w3,w37,w41,w192,w247],[w0,w3,w174,w37,w41,w192,w223],[w0,w10,w3,w280,w37,w41,w192],[w0,w281,w3,w37,w41,w192,w223],[w0,w3,w37,w254,w41,w192,w223],[w0,w10,w3,w232,w41,w192,w223],[w0,w3,w37,w186,w41,w192,w223],[w270,w10,w3,w37,w41,w192],[w0,w10,w3,w37,w282,w41,w192],[w0,w283,w3,w37,w41,w192],[w0,w10,w3,w195,w37,w41,w219],[w0,w10,w3,w284,w37,w41,w192],[w0,w10,w3,w37,w241,w41,w192],[w0,w10,w195,w37,w271,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_1 : fx0 2 lr_T 6 lr_d_2_6_1 := rf0 (nl_not := 127) (nl_bin := 38) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (jx0 lr_P 206 [797685992485225247,14703971747330306295,3391316280630695801,7363652528322405129,15199788450733240080,8007418142779311664,1180805746827276294,17419940977440079760,4611411678338112,4573327184722200163,8605095826662043648,7133897500120321835,17487487985926402305,3110644911836640178,17321178478785245874,487218892712271635,8570631991075754673,17369046073738268444,964033]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_2 : LLN := [[w0,w10,w37,w271,w41,w192],[w0,w10,w3,w195,w37,w41,w247],[w0,w10,w3,w195,w41,w192,w247],[w285,w10,w3,w37,w41,w192,w247],[w285,w10,w3,w37,w41,w192],[w0,w286,w3,w37,w41,w192,w247],[w0,w8,w3,w280,w12,w41,w223],[w0,w8,w281,w3,w287,w41,w223],[w0,w8,w3,w12,w269,w41,w223],[w0,w283,w3,w12,w37,w41,w192],[w0,w8,w3,w12,w288,w41,w192],[w0,w3,w31,w37,w41,w229,w217],[w0,w8,w3,w277,w37,w41,w229],[w0,w8,w3,w31,w200,w41,w192],[w0,w8,w3,w272,w12,w41,w229],[w0,w8,w3,w31,w37,w41,w199],[w0,w8,w3,w276,w254,w41,w192],[w0,w3,w276,w37,w41,w192,w217],[w0,w3,w289,w37,w41,w192],[w0,w3,w272,w37,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_2 : fx0 2 lr_T 6 lr_d_2_6_2 := rf0 (nl_not := 127) (nl_bin := 38) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (jx0 lr_P 195 [13047209883143135712,7003113626008267614,585296385064239200,460264373134692451,4116017033839554832,16154712992444866822,239517891899228945,1153748547821510879,1373699822850170928,1199066019303261983,3534991456270815989,1155770549733539936,9796839579480108848,13110560158639010560,3675020013849619295,12893040413224494609,1262175231]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_3 : LLN := [[w0,w8,w3,w37,w290,w41,w192],[w0,w8,w3,w291,w37,w41,w192],[w0,w3,w289,w12,w37,w41,w192],[w0,w8,w3,w12,w292,w41,w192],[w0,w228,w3,w37,w41,w192,w229],[w0,w228,w3,w12,w37,w41,w229],[w0,w228,w3,w37,w41,w229],[w0,w8,w3,w12,w278,w41,w229],[w0,w8,w228,w3,w293,w41,w229],[w0,w228,w3,w37,w254,w41,w192],[w0,w228,w3,w37,w41,w192,w247],[w253,w0,w8,w3,w200,w41,w192],[w0,w8,w6,w12,w294,w41,w229],[w253,w0,w8,w6,w293,w41,w229],[w0,w8,w3,w37,w278,w41,w229],[w253,w0,w8,w3,w200,w41,w229],[w0,w3,w37,w278,w41,w192,w217],[w0,w8,w198,w37,w41,w192,w229],[w224,w0,w3,w37,w41,w229,w217],[w0,w3,w37,w254,w41,w229,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_3 : fx0 2 lr_T 6 lr_d_2_6_3 := rf0 (nl_not := 127) (nl_bin := 38) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (jx0 lr_P 173 [1180857007004345104,17307615943261761595,15905781568393711618,3535853485686851999,3533392736483221347,3598376312990860016,99367474318828304,13910445863094591281,17294082122834796302,8210924206639222834,1220775005076463360,1181173526077443915,446001488804557040,1153030359288057616,11850878549007]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_4 : LLN := [[w0,w8,w3,w200,w254,w41,w192],[w0,w8,w3,w37,w269,w41,w229],[w0,w3,w37,w186,w41,w229,w217],[w0,w3,w200,w37,w41,w217],[w270,w8,w3,w37,w41,w192,w229],[w0,w8,w3,w200,w186,w41,w192],[w0,w8,w3,w37,w274,w41,w192],[w0,w8,w3,w200,w37,w41,w219],[w0,w8,w3,w200,w41,w219],[w0,w8,w37,w271,w41,w192,w229],[w0,w8,w37,w202,w41,w192,w229],[w0,w8,w200,w202,w41,w192,w229],[w0,w8,w3,w200,w241,w41,w192],[w0,w8,w3,w200,w202,w41,w192],[w0,w8,w200,w202,w41,w192],[w0,w8,w3,w200,w41,w199],[w0,w8,w3,w198,w37,w41,w199],[w0,w8,w198,w37,w41,w192,w199],[w0,w8,w198,w37,w41,w199],[w224,w0,w198,w37,w41,w192,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_4 : fx0 2 lr_T 6 lr_d_2_6_4 := rf0 (nl_not := 127) (nl_bin := 38) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (jx0 lr_P 268 [1207230511382262544,460216051338051939,5994293371554311952,14704085593441591375,1180806558810477908,3533953396582093552,17739971606535496271,8745497204451119268,45866466969645840,15344890676270543633,2181465729689591756,17298493251820707119,1199635428292763395,18324883947235816176,15871524288079073364,5489174298309751568,6214775124376482576,18257440010284322095,8022461209340084453,62084977709227608,5604716544655700753,3532040728949679421,716356782372450191,13674516117042163974,17295626110812360717,15876929274246569175,5980130564363980143,14375487]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_5 : LLN := [[w0,w8,w198,w37,w254,w41,w192],[w0,w198,w37,w41,w192,w217],[w0,w8,w198,w37,w41,w192,w247],[w224,w0,w3,w37,w41,w199,w217],[w224,w0,w3,w37,w41,w199,w235],[w0,w8,w3,w37,w254,w41,w199],[w0,w8,w3,w37,w186,w41,w199],[w224,w0,w3,w254,w41,w192,w217],[w224,w0,w8,w3,w269,w41,w192],[w224,w3,w37,w254,w41,w192,w217],[w224,w0,w3,w195,w41,w192,w217],[w224,w0,w8,w3,w195,w41,w219],[w224,w0,w8,w3,w241,w41,w192],[w0,w3,w195,w37,w254,w41,w217],[w0,w3,w37,w269,w254,w41,w217],[w0,w3,w37,w269,w41,w217],[w0,w3,w37,w273,w254,w41,w192],[w270,w8,w3,w37,w254,w41,w192],[w0,w8,w3,w37,w295,w41,w192],[w0,w8,w37,w254,w271,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_5 : fx0 2 lr_T 6 lr_d_2_6_5 := rf0 (nl_not := 127) (nl_bin := 38) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (jx0 lr_P 187 [16714177635427446544,6880850409349513318,6991303994449442139,4346801671190544495,8013856894985636692,13836800797406159604,13749366068490505,3533671058290827025,7152268716605174017,4688268110626492672,5061788627043914996,3485072464117041695,12398411299044786273,17761934147362108160,157513060793157645,72166532109566307,10305942643157694001,262]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_6 : LLN := [[w285,w8,w3,w37,w254,w41,w192],[w0,w8,w3,w37,w269,w41,w247],[w0,w8,w3,w37,w269,w41,w279],[w0,w10,w3,w37,w269,w41,w192],[w270,w0,w3,w37,w41,w192,w217],[w0,w3,w37,w282,w41,w217],[w0,w3,w37,w241,w41,w192,w217],[w0,w37,w271,w41,w192,w217],[w0,w3,w195,w37,w241,w41,w217],[w0,w3,w37,w241,w41,w217],[w0,w195,w37,w271,w41,w217],[w0,w8,w3,w37,w41,w296],[w0,w8,w3,w37,w282,w41,w247],[w0,w8,w3,w37,w275,w41,w192],[w0,w297,w3,w37,w41,w192],[w0,w8,w3,w37,w298,w41,w192],[w0,w8,w3,w37,w241,w41,w219],[w0,w8,w3,w37,w299,w41,w192],[w0,w8,w37,w241,w271,w41,w192],[w0,w3,w37,w241,w220,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_6 : fx0 2 lr_T 6 lr_d_2_6_6 := rf0 (nl_not := 127) (nl_bin := 38) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (jx0 lr_P 247 [6923775357499937823,7201538804358931216,12758806611017076508,12824017062890259613,4560757739632341760,5428162528186732019,13597696864031223961,1155049383440442876,5425524536265141022,6909068287295889131,5841696921223221494,157513175164712543,17370397230778179856,7147511739128867809,307386254421147654,1004584617356826161,3745291403019894695,2503916143003107430,27883685314366991,1176478542893958543,13106033602058821382,7347463556410925838]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_7 : LLN := [[w0,w8,w3,w37,w241,w41,w247],[w0,w8,w37,w271,w41,w192,w247],[w285,w0,w8,w3,w195,w41,w192],[w0,w297,w3,w12,w37,w41,w192],[w0,w8,w3,w12,w298,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_7 : fx0 2 lr_T 6 lr_d_2_6_7 := rf0 (nl_not := 127) (nl_bin := 38) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (jx0 lr_P 38 [6991996068367983376,11458393238695644575,3387570015204208702,256]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6 : LLN := (((lr_d_2_6_0 ++ lr_d_2_6_1) ++ (lr_d_2_6_2 ++ lr_d_2_6_3)) ++ ((lr_d_2_6_4 ++ lr_d_2_6_5) ++ (lr_d_2_6_6 ++ lr_d_2_6_7)))
theorem lr_l_2_6 : fx0 2 lr_T 6 lr_d_2_6 := (px0 (px0 (px0 lr_l_2_6_0 lr_l_2_6_1) (px0 lr_l_2_6_2 lr_l_2_6_3)) (px0 (px0 lr_l_2_6_4 lr_l_2_6_5) (px0 lr_l_2_6_6 lr_l_2_6_7)))
def lr_x_2_6 := p9 lr_d_2_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_2_6 : 145 = lr_d_2_6.length := by decide +kernel
def lr_d_2_7_0 : LLN := [[w0,w10,w3,w31,w37,w41,w192],[w0,w8,w3,w31,w12,w41,w192,w223],[w0,w8,w10,w3,w277,w12,w41,w192],[w253,w8,w10,w3,w12,w41,w192,w229],[w253,w0,w10,w3,w37,w41,w192],[w0,w10,w3,w37,w41,w192,w229],[w0,w8,w281,w3,w12,w41,w229],[w0,w8,w10,w3,w12,w41,w229,w219],[w224,w0,w10,w3,w37,w41,w192],[w224,w10,w3,w37,w41,w192],[w0,w10,w3,w174,w37,w41,w192],[w0,w281,w10,w3,w37,w41,w192],[w0,w10,w3,w37,w41,w192,w223],[w0,w3,w37,w41,w192,w223],[w0,w10,w3,w37,w186,w41,w192],[w0,w10,w3,w37,w41,w192,w219],[w0,w10,w3,w195,w37,w41,w192],[w0,w10,w3,w37,w41,w192,w247],[w0,w8,w3,w174,w12,w41,w192,w223],[w0,w8,w10,w3,w280,w12,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_0 : fx0 2 lr_T 7 lr_d_2_7_0 := rf0 (nl_not := 57) (nl_bin := 145) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (jx0 lr_P 552 [13988479537156141536,3421367590321268172,5590597400032621265,2462625670804561067,1967246209518146298,1232716366267552146,17846394301096079840,13658147864777947040,1225091468377900075,895472495237340928,18064744110677015339,13893285028952543040,4468470097729358992,10437107034543934360,2501113923885871120,8219351233872134871,2447558895599353259,17806682472822780703,13479048219187702545,1225091467879215344,10589948491138338667,795832063721127727,7713376451570773803,63245280278002479,11741465871917265694,14027519825227489884,1154551785064876721,12948325086051643393,10570715849711886562,2163632377378343837,12739890598232745523,17490024380238906101,931431638641586754,12682435645271968012,12973903815738847957,4781492091791472059,14487041740072306956,1225012510032171232,2376410969735708587,2376413752996715186,13420606010580674847,12758704767448916218,2498228762612541402,12370089630382704562,660952362058465058,5041517001274635038,3094468520412273423,4587800514234855196,5736913972590801912,1154719420343194864,2663669117287134817,12990931612727171663,17316247309827167218,1152975420152549140,73869186361901808,663421245927260179]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_1 : LLN := [[w0,w8,w281,w3,w12,w41,w192,w223],[w0,w8,w281,w3,w12,w41,w223],[w0,w10,w3,w12,w37,w41,w192,w223],[w0,w8,w3,w12,w254,w41,w192,w223],[w0,w8,w10,w3,w287,w41,w192,w223],[w0,w8,w10,w3,w12,w41,w192,w279],[w0,w8,w283,w3,w12,w41,w192],[w26,w0,w8,w12,w41,w229,w219],[w0,w8,w3,w31,w37,w41,w192,w229],[w0,w8,w3,w31,w12,w41,w229,w217],[w0,w8,w300,w31,w12,w41,w192,w229],[w0,w8,w3,w277,w12,w41,w229],[w0,w8,w3,w301,w12,w41,w192,w229],[w224,w0,w8,w3,w31,w37,w41,w192],[w0,w8,w3,w31,w37,w254,w41,w192],[w0,w3,w31,w37,w41,w192,w217],[w0,w8,w3,w276,w37,w41,w192],[w0,w8,w3,w277,w37,w41,w192],[w0,w8,w3,w31,w37,w41,w192,w247],[w0,w8,w3,w289,w12,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_1 : fx0 2 lr_T 7 lr_d_2_7_1 := rf0 (nl_not := 57) (nl_bin := 145) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (jx0 lr_P 375 [11065225739073761552,11294105641531072768,17298433980733850703,1161063510901792656,2073047570313183235,310506413279609092,17487776483862643457,3115269045719413664,11701193297850219307,4471830032426827771,17703966778402607107,10661627528114821941,6902611979208239423,415825793639195354,170182385572372529,1225221521632395313,18397064494151897395,13807395768477924,6931336547689598992,485480904008629008,12334338116692238385,13988709309417009920,5437236604369217013,13030587383596469140,3679722451889407924,2789715059874873589,4281581203297401951,6250351329685761019,1239353016435688853,5712800851413762150,10080732415065110718,5423452632909394507,2526344594427235225,1288048404454198399,10032766096836075953,11527986392659365771,565770470384]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_2 : LLN := [[w0,w8,w3,w272,w12,w41,w192],[w253,w0,w228,w3,w37,w41,w192],[w0,w8,w228,w3,w12,w41,w192,w229],[w0,w8,w228,w3,w12,w41,w229],[w0,w228,w3,w37,w41,w192],[w253,w0,w8,w3,w37,w41,w192,w229],[w253,w0,w8,w6,w12,w41,w229],[w253,w0,w8,w3,w37,w41,w229],[w253,w8,w3,w37,w41,w192,w229],[w302,w0,w8,w3,w37,w41,w192],[w253,w0,w8,w3,w37,w278,w41,w192],[w0,w8,w3,w37,w278,w41,w192],[w253,w0,w8,w3,w37,w254,w41,w192],[w253,w0,w3,w37,w41,w192,w217],[w253,w0,w8,w3,w37,w41,w192,w247],[w224,w0,w8,w3,w37,w41,w192,w229],[w0,w8,w3,w37,w254,w41,w192,w229],[w0,w3,w37,w41,w229,w217],[w0,w8,w3,w37,w186,w41,w192,w229],[w0,w8,w3,w37,w41,w229,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_2 : fx0 2 lr_T 7 lr_d_2_7_2 := rf0 (nl_not := 57) (nl_bin := 145) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (jx0 lr_P 482 [2427741328188313856,13717697346122609791,9492053388068633128,10020791084819480593,13218547357711398731,220965285714974900,12807313869240053776,4468470097729097980,13281052564204932043,3535336526453768076,13309176700547892835,5739540542497185652,4805639848818583736,10058988473113751993,1641963278357326923,4942658427077813008,1067002436215479935,10407761118007708478,8205683823301689361,14670354220934778827,28766651988505614,11044023571684458513,4256183561785245713,8761603312613048247,460229268038804151,16587620545709150449,17689889161461436417,3139254367340035862,96814522458655659,3459075466752689713,3959988649467053667,15328199537718957764,8025702818495513755,7854566032769233150,13056772387699463279,17879033166489334016,7147224447562715126,6887405017613016582,12934157514690040001,5156420415420390293,13526856197379525662,9221665665242434483,14552354129897820659,4746906376763089140,4676342197694356511,11477581272134409051,36025421]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_3 : LLN := [[w0,w8,w3,w195,w37,w41,w192,w229],[w0,w8,w3,w37,w41,w229,w247],[w0,w8,w3,w200,w37,w41,w192,w229],[w0,w8,w3,w200,w37,w41,w192],[w0,w8,w3,w200,w41,w192,w229],[w0,w8,w3,w200,w41,w192],[w0,w8,w3,w37,w41,w192,w279],[w224,w0,w8,w3,w198,w37,w41,w192],[w224,w0,w8,w198,w37,w41,w192],[w0,w8,w198,w37,w41,w192],[w224,w0,w8,w3,w37,w41,w192,w199],[w224,w0,w8,w3,w37,w41,w199],[w0,w8,w3,w37,w41,w192,w199],[w0,w8,w3,w37,w41,w199],[w224,w0,w8,w3,w37,w254,w41,w192],[w224,w0,w8,w3,w254,w41,w192],[w224,w8,w3,w37,w254,w41,w192],[w224,w0,w3,w37,w41,w192,w217],[w224,w0,w8,w3,w37,w186,w41,w192],[w224,w0,w8,w3,w37,w41,w192,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_3 : fx0 2 lr_T 7 lr_d_2_7_3 := rf0 (nl_not := 57) (nl_bin := 145) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (jx0 lr_P 602 [11429929614248907536,7052749385976828149,1007839705271451894,2247581820328887497,4920601456480882797,1154732216430952524,6111225640687206641,12860297386083201973,6455163013601524826,1225062959303441477,13974670811997404467,15306891739550347084,5052830558745599558,3599274472068277324,2292877633883472687,16714200467331437814,10740521840559525716,11480802399389435387,14256694796973525491,1225062955095446724,16086274028578301491,4896611558325353872,9939733278364840185,17828391657545915243,28977599674908787,15842387548572183313,6301647173191831415,13911634322033533623,18242792436359668471,5113797637605128887,7772046836942756715,12343148163700076507,1212296153579609525,8341106224082653283,8121051506907216175,1436655304225852207,11459681375321028508,8466537688152131446,3679722629726408235,8341264382022451302,4270611688526236532,4991206804538913860,41821295865643023,3132758487262966545,4340470101369123615,4806400916535913287,14217460362118401876,3531999943655268179,6712890993023913990,229982691639030191,13212750355706089758,17590808328951820514,6183743418841370945,10124436664782654,17633737833850103347,4961546979357952954,813166361157562927,9177678487181523279,460229805936260561,3387819140771920081,3218802302739951877,105207030805620]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_4 : LLN := [[w224,w0,w8,w3,w195,w41,w192],[w224,w0,w8,w3,w37,w41,w192,w247],[w0,w3,w37,w254,w41,w192,w217],[w0,w8,w3,w37,w254,w186,w41,w192],[w0,w8,w3,w37,w254,w303,w41,w192],[w0,w8,w3,w37,w254,w41,w192,w219],[w0,w8,w3,w195,w37,w254,w41,w192],[w0,w8,w3,w37,w254,w41,w192,w247],[w0,w8,w3,w37,w269,w254,w41,w192],[w0,w8,w3,w37,w269,w41,w192],[w0,w8,w3,w37,w254,w41,w192,w279],[w304,w0,w3,w37,w41,w192,w217],[w0,w3,w37,w186,w41,w192,w217],[w0,w3,w195,w37,w41,w192,w217],[w0,w3,w195,w37,w41,w217],[w270,w0,w8,w3,w37,w41,w192],[w0,w8,w3,w37,w186,w41,w192,w247],[w0,w8,w3,w37,w282,w41,w192],[w305,w0,w8,w3,w37,w41,w192],[w0,w8,w3,w195,w37,w41,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_4 : fx0 2 lr_T 7 lr_d_2_7_4 := rf0 (nl_not := 57) (nl_bin := 145) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (jx0 lr_P 529 [1224998009671017205,1100373710748168021,6725516214213922651,3746167368680382293,3529889245090046736,2166759625288848372,12862827403961496191,862793146430852596,4688004197730336587,2503737924006190764,1169512035662236338,13615704029042638947,14968260647779905796,13825195504804367052,12461741739222503667,7364248508653289663,1988899101098442769,13021233150214141807,12839519481395613939,4319250374208920564,446143012340544575,28766523007692816,10863868614927917537,12890547035091704587,3675015106014421752,17635761112363303398,5414648513553465120,8885548512122801483,1382607156033335855,12246905091051751009,1449583712005278669,6071056589045843215,28729358370525668,2157859598918553361,4769256827751363892,18234868961569010869,15056953697534694480,7364248508552397893,13166035701352567040,6061269468023563965,12823766802598393527,14321111525932792607,2157893851523625463,4897444118676068,1006345469732470545,8884330184610242472,5452504341230449935,7214188623841005547,1155243074982818879,16108095696535970609,11058470266459596865,1048009922087914267,28729358650761460,11825877642190470987,17603252600485773231,130109738832]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_5 : LLN := [[w0,w8,w3,w284,w37,w41,w192],[w0,w8,w3,w195,w37,w241,w41,w192],[w0,w8,w3,w37,w241,w41,w192],[w0,w8,w195,w37,w271,w41,w192],[w0,w8,w37,w271,w41,w192],[w0,w8,w3,w195,w37,w41,w192,w247],[w0,w8,w3,w195,w37,w41,w247],[w0,w8,w3,w195,w41,w192,w247],[w285,w0,w8,w3,w37,w41,w192,w247],[w285,w0,w8,w3,w37,w41,w192],[w0,w8,w297,w3,w12,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_5 : fx0 2 lr_T 7 lr_d_2_7_5 := rf0 (nl_not := 57) (nl_bin := 145) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (jx0 lr_P 320 [1225091270124441856,6796177420742262303,16959063360454480821,7003395522469385643,2602502995119001856,1225208851041370591,6471468091244045875,17420968441920403039,17707986568236291101,17867367545329300509,7346567141135597583,7358336460732976025,2158776667772899147,2188556864065549764,5430987886667358027,166488489049779019,13244188612191015184,15762235762280558266,13048087000210205528,5452711207569320794,4927226146263591851,3535342334126277087,4746517988491288851,1225072225968328190,17568910921139491123,4950779683484140829,3530047368876591695,3679723280924943604,12831022207162450022,4343470711563679418,1020988346209727159,17487776453243510260,3115269045719413556,9520030521268013867,2429906070099983266,3599]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7 : LLN := ((lr_d_2_7_0 ++ (lr_d_2_7_1 ++ lr_d_2_7_2)) ++ (lr_d_2_7_3 ++ (lr_d_2_7_4 ++ lr_d_2_7_5)))
theorem lr_l_2_7 : fx0 2 lr_T 7 lr_d_2_7 := (px0 (px0 lr_l_2_7_0 (px0 lr_l_2_7_1 lr_l_2_7_2)) (px0 lr_l_2_7_3 (px0 lr_l_2_7_4 lr_l_2_7_5)))
def lr_x_2_7 := p9 lr_d_2_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_2_7 : 111 = lr_d_2_7.length := by decide +kernel
def lr_d_2_8_0 : LLN := [[w0,w8,w10,w3,w31,w12,w41,w192],[w253,w0,w8,w10,w3,w12,w41,w192],[w0,w8,w10,w3,w12,w41,w192,w229],[w0,w10,w3,w37,w41,w192],[w0,w8,w10,w3,w174,w12,w41,w192],[w0,w8,w281,w10,w3,w12,w41,w192],[w0,w8,w281,w3,w12,w41,w192],[w0,w8,w10,w3,w12,w41,w192,w223],[w0,w8,w3,w12,w41,w192,w223],[w0,w8,w10,w3,w12,w41,w192,w219],[w0,w8,w3,w12,w41,w192,w268]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_0 : fx0 2 lr_T 8 lr_d_2_8_0 := rf0 (nl_not := 10) (nl_bin := 111) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (jx0 lr_P 516 [2171038349018534144,3227602236706370140,12389735873547221790,13770928761182994735,4886792164578762,2428479314416828433,15648648789851490351,17415900043267912121,1007635747009538573,1154832119567952682,14680327483862233089,11598088161222011660,17787067588018912187,12951139902329261130,5402119626856051643,14486967617367355164,13983958756906371536,17857029609737896188,16848476043510489760,3013508428190306800,16851079142351426335,2454811455304830976,8008011600800916930,2769644468790126326,6666162250929565468,1950373112667300096,10308206538038917902,13370937167419527673,3141527614521184946,2166238907691365049,9850413492397531187,1294815046001069867,18125443186739067675,10054489340490848504,4785274478168248,12739763810530877491,10447242123096030139,17506328682532228399,868265579557887106,14627710410299609097,14487113500719930299,13527893795713825200,17706953866114601211,10433224446536407952,17652862592404637967,1225133652519226512,2507523064437158656,17779967799695626946,9422775031968185137,3434701638487700148,1155503349084308008,12817857633480213297,13381527673839110071,8884443435871483049,1119062024626325432,14128623631204326223,9236984]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_1 : LLN := [[w0,w8,w3,w12,w41,w268],[w26,w0,w8,w31,w12,w41,w192],[w26,w0,w8,w3,w12,w41,w192,w229],[w26,w0,w8,w12,w41,w192,w219],[w0,w8,w3,w31,w12,w41,w192,w229],[w0,w8,w3,w31,w37,w41,w192],[w0,w8,w3,w31,w12,w41,w192,w217],[w0,w8,w306,w31,w12,w41,w192],[w0,w8,w3,w277,w12,w41,w192],[w253,w0,w8,w228,w3,w12,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_1 : fx0 2 lr_T 8 lr_d_2_8_1 := rf0 (nl_not := 10) (nl_bin := 111) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (jx0 lr_P 444 [16329050533089448192,13571022844564322225,6889364976759071387,12889884041491252021,3154979056621415975,9779480738481744510,231549312273610875,6614380551241675024,6593304582329425755,12830293026967112116,18056050398742180069,11592043303857519413,4219743168512374520,3325022191958953987,17685619208437031547,13250340710186743894,11920842364685092791,77652128528641807,12968338914148322240,15719848758280528943,11714410746992952454,13447993759935553448,6691324382916775415,2454743709983641856,12746816693665407692,17645731314502120436,12336476220693422690,8983522322913582204,1153174136181972060,4824976026566001457,3439076599082921404,17431262145124925990,13406636852747190050,135389859252914268,3454533282545406270,12259404827863839486,13097071962419450,8140451016803955473,17811469924518967466,13311138720117108551,9190687889124441987,9284447188697122996,1362418019628518430,16262799384039526401,16264408690532583600,356082398804488880,1092986008403675931,8499638]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_2 : LLN := [[w0,w8,w228,w3,w12,w41,w192],[w253,w0,w8,w3,w12,w41,w192,w229],[w253,w0,w8,w3,w12,w41,w229],[w253,w8,w3,w12,w41,w192,w229],[w253,w0,w8,w6,w12,w41,w192],[w253,w0,w8,w3,w37,w41,w192],[w253,w0,w8,w3,w12,w41,w192,w217],[w0,w8,w3,w6,w12,w41,w192,w229],[w0,w8,w6,w12,w41,w192,w229]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_2 : fx0 2 lr_T 8 lr_d_2_8_2 := rf0 (nl_not := 10) (nl_bin := 111) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (jx0 lr_P 488 [4475189475323011328,13171105937013377851,5697322778820023537,1151562130960605626,1016560696091676913,17912725069532531515,16155274980298102800,9803642052821385489,14126962485202977273,1989338964496015259,989962368166103195,1124714693313170877,229982652823761398,17354898825737844798,14377508489446087181,1007877570869053819,13262427776485707738,15712479489991229321,230213313906711451,14191085116863811870,15603079248023685579,5051127570120912,12948325094013070353,13658781771438272945,12805175552309071805,9288128589100087473,17921898294059696975,1036093909528185717,1950340552571551761,12865558118466001723,7816665209649461188,13310337784897050313,17604522525310472052,11003622878434171844,14514245031028345739,12817559013530009878,13168729304425046451,13064675454103526281,7820797335284789681,1067004777223032684,9232244787980013854,13284417391086505144,9636166247233887877,7901744058748495963,17662838430071877005,2165895799404568321,17786641666850619409,13527889918352816385,13525361620418075835,12116301240512251323,7894086174450223469,141053670427957357,1311]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_3 : LLN := [[w0,w8,w3,w37,w41,w192,w229],[w0,w8,w3,w12,w41,w229,w217],[w0,w8,w306,w3,w12,w41,w192,w229],[w0,w8,w3,w12,w41,w229,w219],[w0,w8,w300,w3,w12,w41,w192,w229],[w224,w0,w8,w3,w37,w41,w192],[w0,w8,w3,w37,w254,w41,w192],[w0,w3,w37,w41,w192,w217],[w0,w8,w3,w37,w186,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_3 : fx0 2 lr_T 8 lr_d_2_8_3 := rf0 (nl_not := 10) (nl_bin := 111) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (jx0 lr_P 521 [14627710283111665920,14264676504082976699,14683129308830025996,5457162879395106491,6628537496105695055,4781668267055234399,18415157254660099196,14487100288189230857,3679722731060433120,13781847996380550112,13383512478786042875,13545626723524787387,6610082743589844815,935699463519189951,14524330575806446009,13491442786210201776,17870302142006419712,6594880124062922897,6557796895165887067,971384966789767816,3535333609631889144,3412564527688728067,18161596541263110028,17852088588053314748,6628319761253882853,12958133426984435656,18226617790456678841,135971107632693192,16105427655519637790,6566782330396734128,6593304582329425755,11212635528995649972,14536335215560465275,1224998864339799549,16072005026234525235,15491678097626873440,5725552397044899708,13164143868238620413,8021745156687085808,13136842748448417521,13164216009499259062,17775908636248983280,16192287801093065493,12398724261910482944,2806146792787221532,16919003337023210351,11467202010234697718,14611242049551910863,18275485150954375674,3674953430062321641,9171288373478883430,11490077195183786819,4765970258700991810,5744199782440235188,13600673786326200500,2454743402406809600,17854397117708247583,15417141909364976473,1090143539112179426,13378823342040609970,248556143974644]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_4 : LLN := [[w0,w8,w3,w37,w41,w192,w219],[w0,w8,w3,w195,w37,w41,w192],[w0,w8,w3,w37,w41,w192,w247],[w304,w0,w8,w3,w12,w41,w192,w217],[w304,w0,w8,w3,w12,w41,w192],[w0,w8,w3,w301,w12,w41,w192],[w0,w8,w306,w12,w41,w192,w219],[w305,w0,w8,w3,w12,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_4 : fx0 2 lr_T 8 lr_d_2_8_4 := rf0 (nl_not := 10) (nl_bin := 111) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (jx0 lr_P 461 [15959649872906490112,14148323620281327394,14153115769722155714,8943625158407777831,12645060603236074210,1155528189720951882,3444498419276649265,14626477543999099123,5462251707522086645,16139585726714829167,14829611470452405936,18279966074710127519,17633017306308457868,17677747624729171321,15059142697878196176,7354660105416147149,17609034939380069135,5714840272648048488,3528657463930387583,18284407989174486046,14136165146026898440,4911161714863705927,3535326915496723215,10446136391353048579,12948325776250130111,13381491484083536307,13308613754601861553,4944395503346425,12804773539611685649,9133226357612619953,4259872588004364591,14518417436359662395,17922041429979935158,12839646855788334059,1432200829618394825,16132737257155800609,18312676096488278448,1368829834779392770,2281227746787851823,16132730024636169145,2733986103065315760,8283197766477161055,8881699330263263880,1133973687977421448,4290541890600767492,16122037270213205803,10127677336354517104,12295593008053203384,11222015396260314055,17921686619815459498,10236548860207664096,30868043931]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8 : LLN := ((lr_d_2_8_0 ++ lr_d_2_8_1) ++ (lr_d_2_8_2 ++ (lr_d_2_8_3 ++ lr_d_2_8_4)))
theorem lr_l_2_8 : fx0 2 lr_T 8 lr_d_2_8 := (px0 (px0 lr_l_2_8_0 lr_l_2_8_1) (px0 lr_l_2_8_2 (px0 lr_l_2_8_3 lr_l_2_8_4)))
def lr_x_1_9 := p9 lr_d_1_9
theorem lr_n_1_9 : 1 = lr_d_1_9.length := rfl
def lr_x_2_8 := p9 lr_d_2_8
theorem lr_n_2_8 : 47 = lr_d_2_8.length := rfl
def lr_d_2_9_0 : LLN := [[w0,w8,w10,w3,w12,w41,w192],[w26,w0,w8,w3,w12,w41,w192],[w0,w8,w3,w31,w12,w41,w192],[w253,w0,w8,w3,w12,w41,w192],[w0,w8,w3,w12,w41,w192,w229],[w0,w8,w3,w6,w12,w41,w192],[w0,w8,w6,w12,w41,w192],[w0,w8,w3,w37,w41,w192],[w0,w8,w3,w12,w41,w192,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_9_0 : fx0 2 lr_T 9 lr_d_2_9_0 := rf0 (nl_not := 1) (nl_bin := 47) (next_not := lr_d_1_9) (next_bin := lr_d_2_8) (nx_not := lr_x_1_9) (nx_bin := lr_x_2_8) (jx0 lr_P 489 [16406914572113416448,13328925979878149152,16407969981686812461,10312149111614722593,15929788301676755195,16269270326169052175,3535329261833271537,12896939494612213251,2288376041003818535,10372062310187213357,8872652991769651450,3535337319617728286,17848589049712950787,3600754302134500109,3439358076316756514,1092732737832508451,18053996525971815084,14464169988585138803,1288085641536566005,15745304681732354481,1144750806301466555,15617407204159454198,3457627686389353979,17418568217839784698,3394413335330933517,1134212631356214236,1225256132885404630,18262373222338125875,1004337470855631647,12969153340112515067,142910259847738415,4681970906359110587,17994447879480840045,7854830643877396306,11239798295643328411,17996297107853130895,39682534165979106,12948150061412135697,5906709342684062243,2495595069079549966,10097679698866872994,1153173426426192418,11690002202475024065,12983792998438374797,5904756610167350499,4256183561785245710,4554254330780339515,16282451882739495141,17671988539638826482,1153173563436384083,1090913111321215793,868614983590580475,11179325497248693295,16410588692238021647,12227881782932373282,18127260627430848783,13897839119569516415,630713059505868272]) lr_cfg (fun _ => lr_l_1_9) (fun _ => lr_l_2_8) lr_n_1_9 lr_n_2_8 rfl rfl (by decide +kernel)
def lr_d_2_9_1 : LLN := [[w0,w8,w306,w3,w12,w41,w192],[w0,w8,w3,w12,w41,w192,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_9_1 : fx0 2 lr_T 9 lr_d_2_9_1 := rf0 (nl_not := 1) (nl_bin := 47) (next_not := lr_d_1_9) (next_bin := lr_d_2_8) (nx_not := lr_x_1_9) (nx_bin := lr_x_2_8) (jx0 lr_P 110 [17501569922515460352,3454533282699354788,12548069326786924030,17645820823420252923,1008295626539760595,14745086309614813212,11208324476447129842,11767805975233769260,12838680891122426410,15272315648972831529,17494420750381624443,37763611250]) lr_cfg (fun _ => lr_l_1_9) (fun _ => lr_l_2_8) lr_n_1_9 lr_n_2_8 rfl rfl (by decide +kernel)
def lr_d_2_9 : LLN := (lr_d_2_9_0 ++ lr_d_2_9_1)
theorem lr_l_2_9 : fx0 2 lr_T 9 lr_d_2_9 := (px0 lr_l_2_9_0 lr_l_2_9_1)
def lr_x_2_9 := p9 lr_d_2_9
theorem lr_n_2_9 : 11 = lr_d_2_9.length := rfl
def lr_d_2_10 : LLN := [[w0,w8,w3,w12,w41,w192]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_10 : fx0 2 lr_T 10 lr_d_2_10 := rf0 (nl_not := 0) (nl_bin := 11) (next_not := []) (next_bin := lr_d_2_9) (nx_not := []) (nx_bin := lr_x_2_9) (jx0 lr_P 40 [15907752999136727296,9028888826633482482,4313880249214046011,17926806739014859660,255919648415616]) lr_cfg (fun _ => cx0 1 lr_T 10) (fun _ => lr_l_2_9) rfl lr_n_2_9 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_root : gx0 2 (W lr_T) 10 theInputs.toFinset := df0 lr_l_2_10 (by decide +kernel)

def T_raw : Nat := 6153136880044408866
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [14]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := gc0 wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact gp0 (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 20) (p2 := 21) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) lr_root h hlt

end PEqualNP.Outside.V_meta_129480__k13

theorem PEqualNP.Outside.V_meta_129480__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6153136880044408866 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6153136880044408866 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129480__k13.upper, PEqualNP.Outside.V_meta_129480__k13.lower⟩
