import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_132979__k13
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
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17216961135462248174
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17506321826814554866
def w6 : Nat := 9982943851654580874
def w7 : Nat := 723401728380766730
def w8 : Nat := 18374966859414961920
def w9 : Nat := 18446462603027742720
def w10 : Nat := 3472328296227680304
def w11 : Nat := 11574427654092267680
def w12 : Nat := 12153149036796881064
def w13 : Nat := 2459565876494606882
def w14 : Nat := 18229723555195321596
def w15 : Nat := 868082074056920076
def w16 : Nat := 12288259087233755784
def w17 : Nat := 13902824189954408688
def w18 : Nat := 12249977906276641280
def w19 : Nat := 18432388630850633676
def w20 : Nat := 3674993371882992384
def w21 : Nat := 10127624197330734220
def w22 : Nat := 4919131752989213764
def w23 : Nat := 17316604797659443280
def w24 : Nat := 18413248040372076424
def w25 : Nat := 8574984534393648896
def w26 : Nat := 8102099357864587376
def w27 : Nat := 9799982325021313024
def w28 : Nat := 47851476196393130
def w29 : Nat := 17325612134355234928
def w30 : Nat := 9291067801709084912
def w31 : Nat := 18420003542893920160
def w32 : Nat := 45036683478958240
def w33 : Nat := 67555025218437360
def w34 : Nat := 17364456273855836410
def w35 : Nat := 768438411859724970
def w36 : Nat := 9259542123273814144
def w37 : Nat := 38281180957114504
def w38 : Nat := 17294086455919964160
def w39 : Nat := 5832250510525092080
def w40 : Nat := 12252792698994076170
def w41 : Nat := 17940362863843014904
def w42 : Nat := 14178673876263027908
def w43 : Nat := 18085043209519168250
def w44 : Nat := 18442521884633399280
def w45 : Nat := 15914838024376868060
def w46 : Nat := 18398876083363901520
def w47 : Nat := 18446743562608443272
def w48 : Nat := 18446593444911478528
def w49 : Nat := 18398883779945297744
def w50 : Nat := 2497847057451721386
def w51 : Nat := 12259548201515919906
def w52 : Nat := 18446594029027030920
def w53 : Nat := 187647121205930
def w54 : Nat := 18446727516610621680
def w55 : Nat := 187063005653538
def w56 : Nat := 18446727550970360056
def w57 : Nat := 18408446370013245552
def w58 : Nat := 18446742978492890880
def w59 : Nat := 17866052336102733808
def w60 : Nat := 8622836010590042026
def w61 : Nat := 18446735213192017904
def w62 : Nat := 150263725852842
def w63 : Nat := 9871750678798369008
def w64 : Nat := 18446612720724707464
def w65 : Nat := 264956532551930
def w66 : Nat := 18446463333172183210
def w67 : Nat := 8613265715350763400
def w68 : Nat := 3713274552840106888
def w69 : Nat := 17363893315312349432
def w70 : Nat := 18446463187143295112
def w71 : Nat := 14719114078010526788
def w72 : Nat := 14699973487531969536
def w73 : Nat := 57421771435671756
def w74 : Nat := 17508573660988502778
def w75 : Nat := 18446612136609155072
def w76 : Nat := 280959580700552
def w77 : Nat := 280375465148160
def w78 : Nat := 18374967443530514312
def w79 : Nat := 150117696964744
def w80 : Nat := 9838394347862163336
def w81 : Nat := 9847833801217706154
def w82 : Nat := 130841883735808
def w83 : Nat := 9871608910517829632
def w84 : Nat := 730144440490
def w85 : Nat := 149533581412352
def w86 : Nat := 584115552392
def w87 : Nat := 18408182006186180608
def w88 : Nat := 4957412933946328268
def w89 : Nat := 1080880403494997760
def w90 : Nat := 12297641735351828480
def w91 : Nat := 18446674533894045888
def w92 : Nat := 6144317044709195724
def w93 : Nat := 14757183328101338124
def w94 : Nat := 4919281870686178508
def w95 : Nat := 13889313184910721216
def w96 : Nat := 211930866303168
def w97 : Nat := 264913582878960
def w98 : Nat := 281251638476748
def w99 : Nat := 225176545447116
def w100 : Nat := 5787213827046133840
def w101 : Nat := 18446686903399861248
def w102 : Nat := 224300372118528
def w103 : Nat := 18446744069414584320
def w104 : Nat := 3363010708239
def w105 : Nat := 14411738713266636800
def w106 : Nat := 15987178197214944733
def w107 : Nat := 18085043205308416000
def w108 : Nat := 14468034567615334600
def w109 : Nat := 18446744069498799365
def w110 : Nat := 14773439577457020165
def w111 : Nat := 14829735431805717965
def w112 : Nat := 18014673391583296000
def w113 : Nat := 6148914691236517205
def w114 : Nat := 361700864190383365
def w115 : Nat := 14411738714108787250
def w116 : Nat := 18446740710698843376
def w117 : Nat := 14411740920913512962
def w118 : Nat := 14411738710753292850
def w119 : Nat := 18446686902527511552
def w120 : Nat := 18446727516357980400
def w121 : Nat := 14699973484109365248
def w122 : Nat := 17938111029702753010
def w123 : Nat := 17938111029568533234
def w124 : Nat := 14699973484968358707
def w125 : Nat := 18226345803934399728
def w126 : Nat := 18446686899104907264
def w127 : Nat := 18446682501058396160
def w128 : Nat := 18446740706455191552
def w129 : Nat := 18446744072850558156
def w130 : Nat := 858993459
def w131 : Nat := 14699973488390962995
def w132 : Nat := 14699976799002283779
def w133 : Nat := 17361641481188930547
def w134 : Nat := 18446462598732840960
def w135 : Nat := 9799982325593975330
def w136 : Nat := 9799982323312239138
def w137 : Nat := 18446686903399874355
def w138 : Nat := 18446682505353361970
def w139 : Nat := 18446740710750158064
def w140 : Nat := 18446740710497513712
def w141 : Nat := 18374966855136706560
def w142 : Nat := 18158790778715962368
def w143 : Nat := 18374963560829746176
def w144 : Nat := 18374910783466294272
def w145 : Nat := 18446687778714209484
def w146 : Nat := 18446740762239237372
def w147 : Nat := 3311470314243
def w148 : Nat := 6148914691809179511
def w149 : Nat := 12297829381900372104
def w150 : Nat := 11087187034704288221
def w151 : Nat := 9838282563039107549
def w152 : Nat := 15948897016257830229
def w153 : Nat := 18446733035475170805
def w154 : Nat := 18226345803984928755
def w155 : Nat := 18226345803783599091
def w156 : Nat := 18226345800549741363
def w157 : Nat := 1248923528725860693
def w158 : Nat := 19057060680021
def w159 : Nat := 7726764066567
def w160 : Nat := 51315471
def w161 : Nat := 18226345803733070064
def w162 : Nat := 18226345799690747904
def w163 : Nat := 12297829379609722880
def w164 : Nat := 18446744072837188608
def w165 : Nat := 17361641481256302583
def w166 : Nat := 18446744070846240085
def w167 : Nat := 17361644844149109759
def w168 : Nat := 2004318071
def w169 : Nat := 18085043208663910400
def w170 : Nat := 14757395255531667456
def w171 : Nat := 18082228416801733360
def w172 : Nat := 5562067518735
def w173 : Nat := 18085043209350738160
def w174 : Nat := 18446727515738259456
def w175 : Nat := 9838263507410083293
def w176 : Nat := 14699973487822757205
def w177 : Nat := 18376374251579311365
def w178 : Nat := 14829735428437116165
def w179 : Nat := 18014673387388928000
def w180 : Nat := 17435107571063452149
def w181 : Nat := 18446727516442194160
def w182 : Nat := 17940362859665948672
def w183 : Nat := 1431655765
def w184 : Nat := 14468034564246732800
def w185 : Nat := 18446744073608952320
def w186 : Nat := 18082228412591636480
def w187 : Nat := 18446744073456906480
def w188 : Nat := 18442521884381737200
def w189 : Nat := 14754017507505389760
def w190 : Nat := 18446744069700915473
def w191 : Nat := 17723342345328784885
def w192 : Nat := 12297829381041378645
def w193 : Nat := 18446462598817054720
def w194 : Nat := 1229782938247303441
def w195 : Nat := 18229723554993205488
def w196 : Nat := 14757395258765525184
def w197 : Nat := 18374966859163299840
def w198 : Nat := 17197820544983690922
def w199 : Nat := 18446725016648871594
def w200 : Nat := 18446736346945485048
def w201 : Nat := 18446682504413890560
def w202 : Nat := 18446462602155393024
def w203 : Nat := 18446744073658236144
def w204 : Nat := 18446462602976428032
def w205 : Nat := 18374966858559310848
def w206 : Nat := 17197820540979511296
def w207 : Nat := 18446740709877795840
def w208 : Nat := 18446744071705233544
def w209 : Nat := 18373277982929243136
def w210 : Nat := 18446738511642032880
def w211 : Nat := 14757395257822316680
def w212 : Nat := 18446739679890963456
def w213 : Nat := 18446727512315658240
def w214 : Nat := 18446744072277895850
def w215 : Nat := 17149969064794259456
def w216 : Nat := 17149969068787297792
def w217 : Nat := 17216961131453612032
def w218 : Nat := 18446744072266754560
def w219 : Nat := 14699973486391101440
def w220 : Nat := 18374966857988876800
def w221 : Nat := 18158790774488039424
def w222 : Nat := 14699973487330639872
def w223 : Nat := 18446686903399809024
def w224 : Nat := 18158790778514632704
def w225 : Nat := 18229723550950883328
def w226 : Nat := 18446462602775101440

def s0_T : Nat := 9114861777597660798
def s0_R : LN := [0,1,2]
def s0_E : L3 := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : f6 s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List d5 := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, d6 true s0_R s0_T s := zNil
def s0_C : List (Nat × L3) := []
def s0_t : Tabs := (s0_C.map (pk0 true s0_Z),[],[[],[1],[0,1],[0],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
def s0_PM : LN := [2,4,8,16,32,64]
def s0_QM : LN := [1,128]
def s0_C16 := p9 s0_t.cuts
def s0_K16 := p9 (s0_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : zx0 true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16 := jx0 s0_B (mk0 s0_Z_ok (by decide)) (by decide +kernel)
def s0_P : LLN := [[0,4,8,1,5,3,2,17,6,7,11,14]]
def s0_d_2 : LLN := [[w0,w1,w2],[w3,w4,w5],[w6,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : r5 true s0_T 2 s0_d_2 := yx0 (nl := 0) (nx := []) (fx0 s0_P 0 []) s0_cfg (r6 true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := p9 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : LLN := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w7,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : r5 true s0_T 3 s0_d_3 := yx0 (nl := 3) (nx := s0_x_2) (fx0 s0_P 4 [8448]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := p9 s0_d_3
theorem s0_n_3 : 3 = s0_d_3.length := rfl
def s0_d_4 : LLN := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : r5 true s0_T 4 s0_d_4 := yx0 (nl := 3) (nx := s0_x_3) (fx0 s0_P 12 [205163978892336]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := r9 s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 9221260942316699640
def s1_R : LN := [0,1,2,3]
def s1_E : L3 := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : f6 s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List d5 := [(12297829382473034410,5,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_Z_ok : ∀ s ∈ s1_Z, d6 true s1_R s1_T s := rk0 (yq0 (w := 1) s1_B s0_B s0_L (by decide +kernel)) zNil
def s1_C : List (Nat × L3) := [(0,[])]
def s1_t : Tabs := (s1_C.map (pk0 true s1_Z),[],[],[3,5,6,7,9,10,11,13,14],[1,2,15])
def s1_PM : LN := [8,32,64,128,512,1024,2048,8192,16384]
def s1_QM : LN := [2,4,32768]
def s1_C16 := p9 s1_t.cuts
def s1_K16 := p9 (s1_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : zx0 true s1_R s1_T s1_E s1_t 1 1 7 9 3 8 19173961 134217727 s1_PM s1_QM s1_C16 s1_K16 := jx0 s1_B (mk0 s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_P : LLN := [[0]]
def s1_d_5 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : r5 true s1_T 5 s1_d_5 := yx0 (nl := 0) (nx := []) (fx0 s1_P 2 [49120]) s1_cfg (r6 true s1_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := r9 s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 9187319877352811200
def s2_R : LN := [0,1,2,3,4]
def s2_E : L3 := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s2_B : f6 s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List d5 := [(18374966859414961920,6,[1,2,0,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_Z_ok : ∀ s ∈ s2_Z, d6 true s2_R s2_T s := rk0 (yq0 (w := 8) s2_B s1_B s1_L (by decide +kernel)) zNil
def s2_C : List (Nat × L3) := [(0,[])]
def s2_t : Tabs := (s2_C.map (pk0 true s2_Z),[],[],[6,7,11,13,14,18,19,20,21,22,26],[2,3,4,5,10,12,23])
def s2_PM : LN := [64,128,2048,8192,16384,262144,524288,1048576,2097152,4194304,67108864]
def s2_QM : LN := [4,8,16,32,1024,4096,8388608]
def s2_C16 := p9 s2_t.cuts
def s2_K16 := p9 (s2_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : zx0 true s2_R s2_T s2_E s2_t 1 1 127 11 7 128 (ofL [72624976668147841,1032]) (ofL [1152921504606846975,131071]) s2_PM s2_QM s2_C16 s2_K16 := jx0 s2_B (mk0 s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_P : LLN := [[0]]
def s2_d_6 : LLN := [[w3,w4,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : r5 true s2_T 6 s2_d_6 := yx0 (nl := 0) (nx := []) (fx0 s2_P 2 [131040]) s2_cfg (r6 true s2_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := r9 s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 10416984888683040912
def s3_R : LN := [0,1,2]
def s3_E : L3 := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : f6 s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List d5 := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, d6 true s3_R s3_T s := zNil
def s3_C : List (Nat × L3) := []
def s3_t : Tabs := (s3_C.map (pk0 true s3_Z),[],[[],[0]],[4,7],[0,3,5,6])
def s3_PM : LN := [16,128]
def s3_QM : LN := [1,8,32,64]
def s3_C16 := p9 s3_t.cuts
def s3_K16 := p9 (s3_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : zx0 true s3_R s3_T s3_E s3_t 0 0 15 2 4 16 17 255 s3_PM s3_QM s3_C16 s3_K16 := jx0 s3_B (mk0 s3_Z_ok (by decide)) (by decide +kernel)
def s3_P : LLN := [[0,3,2,1]]
def s3_d_1 : LLN := [[w10,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : r5 true s3_T 1 s3_d_1 := yx0 (nl := 0) (nx := []) (fx0 s3_P 0 []) s3_cfg (r6 true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := p9 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : LLN := [[w11,w4,w2],[w10,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : r5 true s3_T 2 s3_d_2 := yx0 (nl := 1) (nx := s3_x_1) (fx0 s3_P 2 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := p9 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : LLN := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : r5 true s3_T 3 s3_d_3 := yx0 (nl := 2) (nx := s3_x_2) (fx0 s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := r9 s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 6365935209750747224
def s4_R : LN := [0,1,2]
def s4_E : L3 := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : f6 s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List d5 := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, d6 true s4_R s4_T s := zNil
def s4_C : List (Nat × L3) := []
def s4_t : Tabs := (s4_C.map (pk0 true s4_Z),[],[[]],[3,4,6],[0,1,2,5,7])
def s4_PM : LN := [8,16,64]
def s4_QM : LN := [1,2,4,32,128]
def s4_C16 := p9 s4_t.cuts
def s4_K16 := p9 (s4_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : zx0 true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := jx0 s4_B (mk0 s4_Z_ok (by decide)) (by decide +kernel)
def s4_P : LLN := [[0,1,2,3]]
def s4_d_1 : LLN := [[w3,w5],[w12,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : r5 true s4_T 1 s4_d_1 := yx0 (nl := 0) (nx := []) (fx0 s4_P 0 []) s4_cfg (r6 true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := p9 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : LLN := [[w0,w3,w2],[w13,w3,w2],[w3,w2,w14],[w15,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : r5 true s4_T 2 s4_d_2 := yx0 (nl := 2) (nx := s4_x_1) (fx0 s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := p9 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : LLN := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : r5 true s4_T 3 s4_d_3 := yx0 (nl := 4) (nx := s4_x_2) (fx0 s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := r9 s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 8391460049216894068
def s5_R : LN := [0,1,2]
def s5_E : L3 := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : f6 s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List d5 := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, d6 true s5_R s5_T s := zNil
def s5_C : List (Nat × L3) := []
def s5_t : Tabs := (s5_C.map (pk0 true s5_Z),[],[],[2,4,5,6],[0,7])
def s5_PM : LN := [4,16,32,64]
def s5_QM : LN := [1,128]
def s5_C16 := p9 s5_t.cuts
def s5_K16 := p9 (s5_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : zx0 true s5_R s5_T s5_E s5_t 0 0 3 4 2 4 85 255 s5_PM s5_QM s5_C16 s5_K16 := jx0 s5_B (mk0 s5_Z_ok (by decide)) (by decide +kernel)
def s5_P : LLN := []
def s5_d_2 : LLN := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : r5 true s5_T 2 s5_d_2 := yx0 (nl := 0) (nx := []) (fx0 s5_P 0 []) s5_cfg (r6 true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := r9 s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 15362012734672655664
def s6_R : LN := [0,1,2,3]
def s6_E : L3 := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : f6 s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List d5 := [(12297829382473034410,4,[1,3,2],false),(17361641481138401520,4,[3,0,1],true),(3689348814741910323,3,[0,3,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_Z_ok : ∀ s ∈ s6_Z, d6 true s6_R s6_T s := rk0 (yq0 (w := 1) s6_B s3_B s3_L (by decide +kernel)) (rk0 (yq0 (w := 4) s6_B s4_B s4_L (by decide +kernel)) (rk0 (yq0 (w := 0) s6_B s5_B s5_L (by decide +kernel)) zNil))
def s6_C : List (Nat × L3) := [(0,[]),(1,[(0,0,1)]),(1,[]),(2,[])]
def s6_t : Tabs := (s6_C.map (pk0 true s6_Z),[],[[]],[4,5,8,10,12,14,15],[0,6,9,11,13])
def s6_PM : LN := [16,32,256,1024,4096,16384,32768]
def s6_QM : LN := [1,64,512,2048,8192]
def s6_C16 := p9 s6_t.cuts
def s6_K16 := p9 (s6_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : zx0 true s6_R s6_T s6_E s6_t 4 4 31 7 5 32 1108378657 34359738367 s6_PM s6_QM s6_C16 s6_K16 := jx0 s6_B (mk0 s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_P : LLN := [[0,2,1,4,5,3,6]]
def s6_d_3 : LLN := [[w16,w4,w2,w8],[w3,w17,w4,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : r5 true s6_T 3 s6_d_3 := yx0 (nl := 0) (nx := []) (fx0 s6_P 0 []) s6_cfg (r6 true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := p9 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : LLN := [[w18,w4,w2,w8],[w3,w4,w2,w8,w19],[w20,w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : r5 true s6_T 4 s6_d_4 := yx0 (nl := 2) (nx := s6_x_3) (fx0 s6_P 8 [1090724352]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := p9 s6_d_4
theorem s6_n_4 : 3 = s6_d_4.length := rfl
def s6_d_5 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : r5 true s6_T 5 s6_d_5 := yx0 (nl := 3) (nx := s6_x_4) (fx0 s6_P 13 [16241463764071757536,1]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := r9 s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 17370670739347277056
def s7_R : LN := [0,1,2,3,4]
def s7_E : L3 := [(0,8,9),(1,16,18),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : f6 s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List d5 := [(6148914691236517205,6,[1,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_Z_ok : ∀ s ∈ s7_Z, d6 true s7_R s7_T s := rk0 (yq0 (w := 0) s7_B s6_B s6_L (by decide +kernel)) zNil
def s7_C : List (Nat × L3) := [(0,[])]
def s7_t : Tabs := (s7_C.map (pk0 true s7_Z),[],[],[8,10,16,20,24,28,29,30],[0,9,11,12,13,14,17,18,21,22,25,26])
def s7_PM : LN := [256,1024,65536,1048576,16777216,268435456,536870912,1073741824]
def s7_QM : LN := [1,512,2048,4096,8192,16384,131072,262144,2097152,4194304,33554432,67108864]
def s7_C16 := p9 s7_t.cuts
def s7_K16 := p9 (s7_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : zx0 true s7_R s7_T s7_E s7_t 1 1 4095 8 12 4096 (ofL [281543712968705,16781313]) (ofL [1152921504606846975,68719476735]) s7_PM s7_QM s7_C16 s7_K16 := jx0 s7_B (mk0 s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_P : LLN := [[0]]
def s7_d_6 : LLN := [[w3,w4,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : r5 true s7_T 6 s7_d_6 := yx0 (nl := 0) (nx := []) (fx0 s7_P 2 [118752]) s7_cfg (r6 true s7_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := r9 s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 8970181431921507452
def s8_R : LN := [0,1,2]
def s8_E : L3 := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : f6 s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List d5 := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, d6 true s8_R s8_T s := zNil
def s8_C : List (Nat × L3) := []
def s8_t : Tabs := (s8_C.map (pk0 true s8_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
def s8_PM : LN := [4,8,16,32,64]
def s8_QM : LN := [1,2,128]
def s8_C16 := p9 s8_t.cuts
def s8_K16 := p9 (s8_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : zx0 true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := jx0 s8_B (mk0 s8_Z_ok (by decide)) (by decide +kernel)
def s8_P : LLN := [[0,2,3,1]]
def s8_d_1 : LLN := [[w21,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : r5 true s8_T 1 s8_d_1 := yx0 (nl := 0) (nx := []) (fx0 s8_P 0 []) s8_cfg (r6 true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := p9 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : LLN := [[w0,w4,w2],[w22,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : r5 true s8_T 2 s8_d_2 := yx0 (nl := 1) (nx := s8_x_1) (fx0 s8_P 1 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := p9 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : LLN := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : r5 true s8_T 3 s8_d_3 := yx0 (nl := 2) (nx := s8_x_2) (fx0 s8_P 4 [12321]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := r9 s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 15625477333024561368
def s9_R : LN := [0,1,2]
def s9_E : L3 := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : f6 s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List d5 := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, d6 true s9_R s9_T s := zNil
def s9_C : List (Nat × L3) := []
def s9_t : Tabs := (s9_C.map (pk0 true s9_Z),[],[],[3,4,7],[1,2,5])
def s9_PM : LN := [8,16,128]
def s9_QM : LN := [2,4,32]
def s9_C16 := p9 s9_t.cuts
def s9_K16 := p9 (s9_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : zx0 true s9_R s9_T s9_E s9_t 0 0 7 3 3 8 73 511 s9_PM s9_QM s9_C16 s9_K16 := jx0 s9_B (mk0 s9_Z_ok (by decide)) (by decide +kernel)
def s9_P : LLN := []
def s9_d_2 : LLN := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : r5 true s9_T 2 s9_d_2 := yx0 (nl := 0) (nx := []) (fx0 s9_P 0 []) s9_cfg (r6 true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := r9 s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 9212253605620907992
def s10_R : LN := [0,1,2,3]
def s10_E : L3 := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : f6 s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List d5 := [(17361641481138401520,4,[1,3,0],true),(14757395258967641292,5,[0,2,3],false),(12297829382473034410,4,[2,1,3],false),(71777214294589695,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ s ∈ s10_Z, d6 true s10_R s10_T s := rk0 (yq0 (w := 4) s10_B s3_B s3_L (by decide +kernel)) (rk0 (yq0 (w := 2) s10_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 1) s10_B s8_B s8_L (by decide +kernel)) (rk0 (yq0 (w := 0) s10_B s9_B s9_L (by decide +kernel)) zNil)))
def s10_C : List (Nat × L3) := [(0,[(3,1,2),(0,0,2)]),(1,[(2,0,2),(3,3,1)]),(2,[]),(2,[(0,0,2)]),(1,[(2,0,1)]),(2,[(0,0,1)]),(1,[]),(1,[(2,0,2)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(0,[]),(0,[(3,1,2)]),(1,[(2,1,2),(3,3,0)]),(1,[(0,0,1)]),(3,[]),(0,[(0,1,2)]),(1,[(0,1,2)]),(1,[(2,1,2)])]
def s10_t : Tabs := (s10_C.map (pk0 true s10_Z),[],[[]],[3,4,6,7,8,9,10,11,13,14],[0,1,2,5,15])
def s10_PM : LN := [8,16,64,128,256,512,1024,2048,8192,16384]
def s10_QM : LN := [1,2,4,32,32768]
def s10_C16 := p9 s10_t.cuts
def s10_K16 := p9 (s10_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : zx0 true s10_R s10_T s10_E s10_t 18 18 31 10 5 32 36319351833633 1125899906842623 s10_PM s10_QM s10_C16 s10_K16 := jx0 s10_B (mk0 s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_P : LLN := [[2,6,10,14,1,9,0,18,19,25,3,26,29,11,7,20],[23,24,27,30,31,17,8,21,22,28,13,16,4,5,12,32],[15,33,34,35,36,37,38]]
def s10_d_2 : LLN := [[w0,w23,w24],[w25,w0,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : r5 true s10_T 2 s10_d_2 := yx0 (nl := 0) (nx := []) (fx0 s10_P 1 [6]) s10_cfg (r6 true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := p9 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : LLN := [[w26,w0,w11,w8],[w27,w3,w2,w24],[w28,w0,w2,w24],[w0,w3,w29,w8],[w30,w0,w3,w8],[w28,w25,w0,w2],[w0,w2,w8,w31],[w32,w0,w2,w8],[w33,w0,w11,w8],[w28,w0,w34,w8],[w28,w0,w23,w8],[w0,w23,w2,w8],[w0,w23,w8],[w35,w0,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : r5 true s10_T 3 s10_d_3 := yx0 (nl := 2) (nx := s10_x_2) (fx0 s10_P 12 [77689348441735]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := p9 s10_d_3
theorem s10_n_3 : 14 = s10_d_3.length := rfl
def s10_d_4 : LLN := [[w36,w0,w3,w2,w8],[w26,w0,w3,w2,w8],[w27,w0,w3,w2,w8],[w0,w3,w2,w8,w24],[w37,w0,w3,w2,w8],[w25,w0,w3,w2,w8],[w0,w11,w2,w8],[w28,w0,w2,w8],[w0,w3,w38,w2,w8],[w33,w0,w3,w2,w8],[w3,w4,w2,w8,w31],[w32,w3,w4,w2,w8],[w28,w11,w4,w2,w8],[w33,w11,w3,w4,w8],[w39,w3,w4,w2,w8],[w28,w3,w4,w34,w8],[w28,w3,w4,w23,w8],[w3,w4,w23,w2,w8],[w3,w4,w23,w8],[w35,w3,w4,w2,w8],[w40,w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : r5 true s10_T 4 s10_d_4 := yx0 (nl := 14) (nx := s10_x_3) (fx0 s10_P 73 [12755522920470621212,527226535909837659,2011837521531868848,696281571070247051,8881110571388529419,13422005940136296114,3971906]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := p9 s10_d_4
theorem s10_n_4 : 21 = s10_d_4.length := rfl
def s10_d_5 : LLN := [[w0,w3,w2,w8],[w11,w3,w4,w2,w8],[w18,w3,w4,w2,w8],[w28,w3,w4,w2,w8],[w3,w4,w38,w2,w8],[w33,w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : r5 true s10_T 5 s10_d_5 := yx0 (nl := 21) (nx := s10_x_4) (fx0 s10_P 128 [413694225160696081,12692686711303823467,18087331225387643167,12698376934420242539,13849659896690880795,2480387435280401205,12684734696815904706,219562761867232008,2535002195124428972,2459997913858441243,9608815500307323]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := p9 s10_d_5
theorem s10_n_5 : 6 = s10_d_5.length := rfl
def s10_d_6 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : r5 true s10_T 6 s10_d_6 := yx0 (nl := 6) (nx := s10_x_5) (fx0 s10_P 18 [1210066079385248113,632478558]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := r9 s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 9141245186177514000
def s11_R : LN := [0,1,2,3,4]
def s11_E : L3 := [(0,4,5),(1,4,6),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s11_B : f6 s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List d5 := [(18446462603027742720,7,[0,3,2,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_Z_ok : ∀ s ∈ s11_Z, d6 true s11_R s11_T s := rk0 (yq0 (w := 16) s11_B s10_B s10_L (by decide +kernel)) zNil
def s11_C : List (Nat × L3) := [(0,[])]
def s11_t : Tabs := (s11_C.map (pk0 true s11_Z),[],[],[4,11,13,19,22,25,26,28],[0,3,5,6,10,15,17,24])
def s11_PM : LN := [16,2048,8192,524288,4194304,33554432,67108864,268435456]
def s11_QM : LN := [1,8,32,64,1024,32768,131072,16777216]
def s11_C16 := p9 s11_t.cuts
def s11_K16 := p9 (s11_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : zx0 true s11_R s11_T s11_E s11_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s11_PM s11_QM s11_C16 s11_K16 := jx0 s11_B (mk0 s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_P : LLN := [[0]]
def s11_d_7 : LLN := [[w3,w4,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : r5 true s11_T 7 s11_d_7 := yx0 (nl := 0) (nx := []) (fx0 s11_P 2 [110560]) s11_cfg (r6 true s11_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 8 := r9 s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 6915382748194037752
def s12_R : LN := [0,1,2,3]
def s12_E : L3 := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : f6 s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List d5 := [(14757395258967641292,5,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_Z_ok : ∀ s ∈ s12_Z, d6 true s12_R s12_T s := rk0 (yq0 (w := 2) s12_B s0_B s0_L (by decide +kernel)) zNil
def s12_C : List (Nat × L3) := [(0,[])]
def s12_t : Tabs := (s12_C.map (pk0 true s12_Z),[],[],[3,5,6,9,10,12],[1,2,13])
def s12_PM : LN := [8,32,64,512,1024,4096]
def s12_QM : LN := [2,4,8192]
def s12_C16 := p9 s12_t.cuts
def s12_K16 := p9 (s12_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : zx0 true s12_R s12_T s12_E s12_t 1 1 7 6 3 8 37449 262143 s12_PM s12_QM s12_C16 s12_K16 := jx0 s12_B (mk0 s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_P : LLN := [[0]]
def s12_d_5 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : r5 true s12_T 5 s12_d_5 := yx0 (nl := 0) (nx := []) (fx0 s12_P 2 [53216]) s12_cfg (r6 true s12_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := r9 s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 3761688987579986996
def s13_R : LN := [0,1,2]
def s13_E : L3 := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : f6 s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List d5 := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, d6 true s13_R s13_T s := zNil
def s13_C : List (Nat × L3) := []
def s13_t : Tabs := (s13_C.map (pk0 true s13_Z),[],[[]],[2,4,5],[0,1,3,6,7])
def s13_PM : LN := [4,16,32]
def s13_QM : LN := [1,2,8,64,128]
def s13_C16 := p9 s13_t.cuts
def s13_K16 := p9 (s13_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : zx0 true s13_R s13_T s13_E s13_t 0 0 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16 := jx0 s13_B (mk0 s13_Z_ok (by decide)) (by decide +kernel)
def s13_P : LLN := [[0,1,2,3]]
def s13_d_1 : LLN := [[w4,w41],[w42,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : r5 true s13_T 1 s13_d_1 := yx0 (nl := 0) (nx := []) (fx0 s13_P 0 []) s13_cfg (r6 true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := p9 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : LLN := [[w0,w4,w2],[w22,w4,w2],[w4,w2,w43],[w7,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : r5 true s13_T 2 s13_d_2 := yx0 (nl := 2) (nx := s13_x_1) (fx0 s13_P 2 [16]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := p9 s13_d_2
theorem s13_n_2 : 4 = s13_d_2.length := rfl
def s13_d_3 : LLN := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : r5 true s13_T 3 s13_d_3 := yx0 (nl := 4) (nx := s13_x_2) (fx0 s13_P 4 [12816]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := r9 s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 6878227484323897204
def s14_R : LN := [0,1,2,3]
def s14_E : L3 := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : f6 s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List d5 := [(71777214294589695,3,[0,1,2],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_Z_ok : ∀ s ∈ s14_Z, d6 true s14_R s14_T s := rk0 (yq0 (w := 0) s14_B s5_B s5_L (by decide +kernel)) (rk0 (yq0 (w := 1) s14_B s13_B s13_L (by decide +kernel)) (rk0 (yq0 (w := 0) s14_B s8_B s8_L (by decide +kernel)) zNil))
def s14_C : List (Nat × L3) := [(0,[]),(1,[(1,0,2)]),(2,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (pk0 true s14_Z),[],[[]],[2,4,5,6,8,11,12,14],[0,3,7,13,15])
def s14_PM : LN := [4,16,32,64,256,2048,4096,16384]
def s14_QM : LN := [1,8,128,8192,32768]
def s14_C16 := p9 s14_t.cuts
def s14_K16 := p9 (s14_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : zx0 true s14_R s14_T s14_E s14_t 4 4 31 8 5 32 35468117025 1099511627775 s14_PM s14_QM s14_C16 s14_K16 := jx0 s14_B (mk0 s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_P : LLN := [[2,3,0,5,1,4,6]]
def s14_d_3 : LLN := [[w16,w2,w8,w19],[w3,w2,w19,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : r5 true s14_T 3 s14_d_3 := yx0 (nl := 0) (nx := []) (fx0 s14_P 0 []) s14_cfg (r6 true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := p9 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : LLN := [[w3,w2,w8,w19],[w3,w4,w2,w8,w44],[w33,w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : r5 true s14_T 4 s14_d_4 := yx0 (nl := 2) (nx := s14_x_3) (fx0 s14_P 9 [12887213378]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := p9 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := rfl
def s14_d_5 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : r5 true s14_T 5 s14_d_5 := yx0 (nl := 3) (nx := s14_x_4) (fx0 s14_P 14 [7142709369256153568,2]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := r9 s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 8610450922633328510
def s15_R : LN := [0,1,2,3]
def s15_E : L3 := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : f6 s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List d5 := [(1085102592571150095,5,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_Z_ok : ∀ s ∈ s15_Z, d6 true s15_R s15_T s := rk0 (yq0 (w := 0) s15_B s0_B s0_L (by decide +kernel)) zNil
def s15_C : List (Nat × L3) := [(0,[])]
def s15_t : Tabs := (s15_C.map (pk0 true s15_Z),[],[],[1,2,3,4,8,13,14],[0,7,11,15])
def s15_PM : LN := [2,4,8,16,256,8192,16384]
def s15_QM : LN := [1,128,2048,32768]
def s15_C16 := p9 s15_t.cuts
def s15_K16 := p9 (s15_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : zx0 true s15_R s15_T s15_E s15_t 1 1 15 7 4 16 17895697 268435455 s15_PM s15_QM s15_C16 s15_K16 := jx0 s15_B (mk0 s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_P : LLN := [[0]]
def s15_d_5 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : r5 true s15_T 5 s15_d_5 := yx0 (nl := 0) (nx := []) (fx0 s15_P 2 [49120]) s15_cfg (r6 true s15_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := r9 s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 8639161808351164388
def s16_R : LN := [0,1,2,3]
def s16_E : L3 := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : f6 s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List d5 := [(17361641481138401520,5,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, d6 true s16_R s16_T s := rk0 (yq0 (w := 4) s16_B s0_B s0_L (by decide +kernel)) zNil
def s16_C : List (Nat × L3) := [(0,[])]
def s16_t : Tabs := (s16_C.map (pk0 true s16_Z),[],[],[2,5,7,8,13,14],[0,1,3,4,15])
def s16_PM : LN := [4,32,128,256,8192,16384]
def s16_QM : LN := [1,2,8,16,32768]
def s16_C16 := p9 s16_t.cuts
def s16_K16 := p9 (s16_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : zx0 true s16_R s16_T s16_E s16_t 1 1 31 6 5 32 34636833 1073741823 s16_PM s16_QM s16_C16 s16_K16 := jx0 s16_B (mk0 s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_P : LLN := [[0]]
def s16_d_5 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : r5 true s16_T 5 s16_d_5 := yx0 (nl := 0) (nx := []) (fx0 s16_P 2 [45024]) s16_cfg (r6 true s16_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := r9 s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 18435766382111555544
def s17_R : LN := [0,1,2,3]
def s17_E : L3 := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : f6 s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List d5 := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, d6 true s17_R s17_T s := zNil
def s17_C : List (Nat × L3) := []
def s17_t : Tabs := (s17_C.map (pk0 true s17_Z),[],[],[3,4,8,9],[0,1,2,5])
def s17_PM : LN := [8,16,256,512]
def s17_QM : LN := [1,2,4,32]
def s17_C16 := p9 s17_t.cuts
def s17_K16 := p9 (s17_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : zx0 true s17_R s17_T s17_E s17_t 0 0 15 4 4 16 4369 65535 s17_PM s17_QM s17_C16 s17_K16 := jx0 s17_B (mk0 s17_Z_ok (by decide)) (by decide +kernel)
def s17_P : LLN := []
def s17_d_3 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : r5 true s17_T 3 s17_d_3 := yx0 (nl := 0) (nx := []) (fx0 s17_P 0 []) s17_cfg (r6 true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := r9 s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 8536140394893047414
def s18_R : LN := [0,1,2]
def s18_E : L3 := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B : f6 s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List d5 := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, d6 true s18_R s18_T s := zNil
def s18_C : List (Nat × L3) := []
def s18_t : Tabs := (s18_C.map (pk0 true s18_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
def s18_PM : LN := [2,4,16,32,64]
def s18_QM : LN := [1,8,128]
def s18_C16 := p9 s18_t.cuts
def s18_K16 := p9 (s18_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : zx0 true s18_R s18_T s18_E s18_t 0 0 7 5 3 8 4681 32767 s18_PM s18_QM s18_C16 s18_K16 := jx0 s18_B (mk0 s18_Z_ok (by decide)) (by decide +kernel)
def s18_P : LLN := [[0,2,1,3]]
def s18_d_1 : LLN := [[w3,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_1 : r5 true s18_T 1 s18_d_1 := yx0 (nl := 0) (nx := []) (fx0 s18_P 0 []) s18_cfg (r6 true s18_T 0) rfl rfl (by decide +kernel)
def s18_x_1 := p9 s18_d_1
theorem s18_n_1 : 1 = s18_d_1.length := rfl
def s18_d_2 : LLN := [[w3,w4,w43],[w10,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : r5 true s18_T 2 s18_d_2 := yx0 (nl := 1) (nx := s18_x_1) (fx0 s18_P 1 [0]) s18_cfg s18_l_1 s18_n_1 rfl (by decide +kernel)
def s18_x_2 := p9 s18_d_2
theorem s18_n_2 : 2 = s18_d_2.length := rfl
def s18_d_3 : LLN := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : r5 true s18_T 3 s18_d_3 := yx0 (nl := 2) (nx := s18_x_2) (fx0 s18_P 4 [12321]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := r9 s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 6292187640553953106
def s19_R : LN := [0,1,2,3]
def s19_E : L3 := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : f6 s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List d5 := [(3689348814741910323,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_Z_ok : ∀ s ∈ s19_Z, d6 true s19_R s19_T s := rk0 (yq0 (w := 0) s19_B s18_B s18_L (by decide +kernel)) zNil
def s19_C : List (Nat × L3) := [(0,[])]
def s19_t : Tabs := (s19_C.map (pk0 true s19_Z),[],[],[1,4,6,8,9,10],[0,2,3,5,11,13])
def s19_PM : LN := [2,16,64,256,512,1024]
def s19_QM : LN := [1,4,8,32,2048,8192]
def s19_C16 := p9 s19_t.cuts
def s19_K16 := p9 (s19_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : zx0 true s19_R s19_T s19_E s19_t 1 1 63 6 6 64 1090785345 68719476735 s19_PM s19_QM s19_C16 s19_K16 := jx0 s19_B (mk0 s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_P : LLN := [[0]]
def s19_d_4 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : r5 true s19_T 4 s19_d_4 := yx0 (nl := 0) (nx := []) (fx0 s19_P 2 [1504]) s19_cfg (r6 true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := r9 s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 8608488148348403292
def s20_R : LN := [0,1,2,3,4]
def s20_E : L3 := [(0,4,5),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : f6 s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List d5 := [(1085102592571150095,6,[0,3,1,4],false),(71777214294589695,6,[0,2,1,4],false),(18374966859414961920,6,[0,1,2,4],false),(281470681808895,6,[0,2,3,1],false),(3689348814741910323,4,[0,3,2,4],false),(12297829382473034410,5,[1,2,4,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_Z_ok : ∀ s ∈ s20_Z, d6 true s20_R s20_T s := rk0 (yq0 (w := 0) s20_B s12_B s12_L (by decide +kernel)) (rk0 (yq0 (w := 0) s20_B s14_B s14_L (by decide +kernel)) (rk0 (yq0 (w := 8) s20_B s15_B s15_L (by decide +kernel)) (rk0 (yq0 (w := 0) s20_B s16_B s16_L (by decide +kernel)) (rk0 (yq0 (w := 0) s20_B s17_B s17_L (by decide +kernel)) (rk0 (yq0 (w := 1) s20_B s19_B s19_L (by decide +kernel)) zNil)))))
def s20_C : List (Nat × L3) := [(0,[]),(1,[(2,0,2),(1,4,1)]),(2,[(2,0,1),(1,4,2)]),(3,[(2,0,3),(1,4,1)]),(4,[]),(5,[]),(0,[(0,0,2)]),(1,[]),(2,[]),(3,[]),(3,[(0,0,3)]),(0,[(2,0,2)]),(1,[(2,0,2)]),(2,[(2,0,1)]),(3,[(2,0,3)])]
def s20_t : Tabs := (s20_C.map (pk0 true s20_Z),[],[[]],[2,3,4,6,9,10,12,13,14,17,18,21,24],[0,1,5,7,8,15,19,23])
def s20_PM : LN := [4,8,16,64,512,1024,4096,8192,16384,131072,262144,2097152,16777216]
def s20_QM : LN := [1,2,32,128,256,32768,524288,8388608]
def s20_C16 := p9 s20_t.cuts
def s20_K16 := p9 (s20_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : zx0 true s20_R s20_T s20_E s20_t 15 15 255 13 8 256 (ofL [72340172838076673,68988964880]) (ofL [1152921504606846975,17592186044415]) s20_PM s20_QM s20_C16 s20_K16 := jx0 s20_B (mk0 s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_P : LLN := [[5,0,8,4,9,7,10,11,1,2,14,6,12,13,3,15],[16]]
def s20_d_5 : LLN := [[w13,w3,w4,w5,w8,w9],[w3,w4,w5,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : r5 true s20_T 5 s20_d_5 := yx0 (nl := 0) (nx := []) (fx0 s20_P 13 [618035183321975169]) s20_cfg (r6 true s20_T 4) rfl rfl (by decide +kernel)
def s20_x_5 := p9 s20_d_5
theorem s20_n_5 : 2 = s20_d_5.length := rfl
def s20_d_6 : LLN := [[w0,w3,w4,w2,w8,w9],[w13,w3,w4,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : r5 true s20_T 6 s20_d_6 := yx0 (nl := 2) (nx := s20_x_5) (fx0 s20_P 73 [5990389285972410371,3678141136184292933,8408501993874350947,5918488938914346843,12257438601692007076,1780602]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := p9 s20_d_6
theorem s20_n_6 : 2 = s20_d_6.length := rfl
def s20_d_7 : LLN := [[w3,w4,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : r5 true s20_T 7 s20_d_7 := yx0 (nl := 2) (nx := s20_x_6) (fx0 s20_P 35 [153212551596191819,16221478972274312196,159419273539]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := r9 s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 4574601124375183228
def s21_R : LN := [0,1,2,3]
def s21_E : L3 := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : f6 s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List d5 := [(6148914691236517205,5,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ s ∈ s21_Z, d6 true s21_R s21_T s := rk0 (yq0 (w := 0) s21_B s0_B s0_L (by decide +kernel)) zNil
def s21_C : List (Nat × L3) := [(0,[])]
def s21_t : Tabs := (s21_C.map (pk0 true s21_Z),[],[],[2,3,4,5,6,8,9,10,12],[0,1,7,14])
def s21_PM : LN := [4,8,16,32,64,256,512,1024,4096]
def s21_QM : LN := [1,2,128,16384]
def s21_C16 := p9 s21_t.cuts
def s21_K16 := p9 (s21_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : zx0 true s21_R s21_T s21_E s21_t 1 1 15 9 4 16 4581298449 68719476735 s21_PM s21_QM s21_C16 s21_K16 := jx0 s21_B (mk0 s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_P : LLN := [[0]]
def s21_d_5 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : r5 true s21_T 5 s21_d_5 := yx0 (nl := 0) (nx := []) (fx0 s21_P 2 [53216]) s21_cfg (r6 true s21_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := r9 s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 8646770377277538264
def s22_R : LN := [0,1,2,3,4]
def s22_E : L3 := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : f6 s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List d5 := [(11574427654092267680,4,[1,3,4],false),(868082074056920076,5,[0,3,4],false),(14757395258967641292,6,[0,3,2,4],false),(723401728380766730,5,[1,3,4],false),(225176545447116,5,[0,2,3],false),(12297829382473034410,6,[2,1,3,4],false),(281470681808895,7,[0,1,2,3],false),(264913582878960,4,[1,3,0],true),(1085102592571150095,6,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(1095216660735,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_Z_ok : ∀ s ∈ s22_Z, d6 true s22_R s22_T s := rk0 (yq0 (w := 5) s22_B s18_B s18_L (by decide +kernel)) (rk0 (yq0 (w := 2) s22_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 2) s22_B s15_B s15_L (by decide +kernel)) (rk0 (yq0 (w := 1) s22_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 2) s22_B s0_B s0_L (by decide +kernel)) (rk0 (yq0 (w := 1) s22_B s21_B s21_L (by decide +kernel)) (rk0 (yq0 (w := 0) s22_B s10_B s10_L (by decide +kernel)) (rk0 (yq0 (w := 4) s22_B s3_B s3_L (by decide +kernel)) (rk0 (yq0 (w := 0) s22_B s1_B s1_L (by decide +kernel)) (rk0 (yq0 (w := 0) s22_B s17_B s17_L (by decide +kernel)) (rk0 (yq0 (w := 0) s22_B s9_B s9_L (by decide +kernel)) zNil))))))))))
set_option maxRecDepth 16384 in
def s22_C : List (Nat × L3) := [(0,[]),(1,[(0,0,1),(1,0,1)]),(2,[(2,0,1),(1,4,3)]),(1,[(2,0,1),(1,3,2)]),(3,[]),(4,[(2,0,2)]),(4,[]),(5,[(1,1,2),(0,1,2)]),(6,[(0,0,1),(1,0,3)]),(4,[(0,0,2)]),(3,[(3,0,1),(1,3,2)]),(7,[(3,1,2),(0,0,2)]),(3,[(3,1,2)]),(0,[(1,1,2)]),(5,[]),(2,[(2,0,1)]),(4,[(1,0,2)]),(3,[(0,0,1),(1,0,1)]),(8,[]),(7,[(0,0,2)]),(5,[(2,1,2),(1,4,3)]),(9,[]),(2,[(3,0,1),(1,4,3)]),(10,[]),(2,[]),(3,[(1,0,1)]),(6,[(0,0,1),(2,0,3)]),(1,[(2,0,1)]),(2,[(2,0,1),(1,4,2)]),(5,[(3,1,2)]),(1,[]),(1,[(0,0,1)]),(2,[(1,0,1)]),(3,[(2,0,1),(1,3,2)]),(3,[(2,0,1),(3,3,2)]),(3,[(3,0,1),(3,3,2)]),(5,[(0,1,2)]),(3,[(3,0,1)]),(5,[(2,1,2)]),(6,[(0,0,1),(1,4,3)]),(2,[(3,0,1)]),(6,[(0,0,1),(3,4,3)]),(3,[(0,0,1)]),(3,[(2,0,1)]),(6,[(2,0,3),(1,4,2)]),(6,[(0,0,1)]),(6,[(0,0,3)]),(6,[(2,0,3)]),(6,[(1,2,3)]),(6,[(3,2,3)]),(6,[])]
def s22_t : Tabs := (s22_C.map (pk0 true s22_Z),[],[[]],[3,4,6,7,8,9,10,11,12,13,14,16,17,18,19,21,23,25,26,29],[0,1,2,5,15,27,31])
def s22_PM : LN := [8,16,64,128,256,512,1024,2048,4096,8192,16384,65536,131072,262144,524288,2097152,8388608,33554432,67108864,536870912]
def s22_QM : LN := [1,2,4,32,32768,134217728,2147483648]
def s22_C16 := p9 s22_t.cuts
def s22_K16 := p9 (s22_t.kws.map kv0)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : zx0 true s22_R s22_T s22_E s22_t 51 51 127 20 7 128 (ofL [72624976668147841,580999813345182728,8256]) (ofL [1152921504606846975,1152921504606846975,1048575]) s22_PM s22_QM s22_C16 s22_K16 := jx0 s22_B (mk0 s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_P : LLN := [[4,14,6,24,18,0,30,15,9,21,36,5,31,26,10,25],[38,29,7,52,19,56,65,27,28,32,51,1,55,60,67,71],[80,53,54,58,59,61,37,44,47,2,57,66,23,76,40,62],[64,68,69,70,20,79,82,3,63,74,75,77,81,92,95,96],[141,45,46,50,72,73,90,131,132,133,143,8,22,78,83,85],[87,97,98,110,111,126,135,137,144,41,16,84,86,88,89,93],[94,99,100,101,102,103,33,104,105,106,109,113,114,115,116,117],[118,119,120,121,122,123,125,127,128,129,130,136,138,139,142,39],[48,11,13,17,91,107,108,112,124,134,140,43,12,34,35,42],[145,146,147,49]]
def s22_d_2 : LLN := [[w0,w46,w47],[w0,w46,w48],[w0,w49,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : r5 true s22_T 2 s22_d_2 := yx0 (nl := 0) (nx := []) (fx0 s22_P 0 []) s22_cfg (r6 true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := p9 s22_d_2
theorem s22_n_2 : 3 = s22_d_2.length := rfl
def s22_d_3 : LLN := [[w50,w0,w2,w48],[w0,w51,w2,w48],[w27,w3,w2,w52],[w53,w27,w24,w54],[w53,w27,w2,w47],[w27,w3,w54,w47],[w0,w46,w24,w9],[w28,w0,w54,w47],[w55,w0,w8,w56],[w53,w0,w8,w57],[w0,w3,w57,w58],[w28,w0,w59,w48],[w60,w0,w2,w48],[w28,w0,w48,w54],[w28,w0,w34,w48],[w28,w0,w48,w61],[w62,w0,w8,w61],[w63,w3,w8,w64],[w25,w0,w46,w9],[w53,w0,w63,w8],[w65,w0,w8,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : r5 true s22_T 3 s22_d_3 := yx0 (nl := 3) (nx := s22_x_2) (fx0 s22_P 6 [9575303216123]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := p9 s22_d_3
theorem s22_n_3 : 21 = s22_d_3.length := rfl
def s22_d_4_0 : LLN := [[w67,w3,w4,w2,w9],[w50,w0,w2,w24,w9],[w0,w51,w2,w24,w9],[w68,w3,w2,w24,w9],[w37,w3,w4,w2,w48],[w51,w4,w69,w8,w9],[w51,w4,w2,w8,w70],[w3,w71,w2,w8,w70],[w3,w4,w69,w8,w70],[w3,w72,w2,w8,w70],[w3,w4,w8,w70,w56],[w28,w0,w4,w2,w48],[w0,w3,w72,w2,w48],[w73,w0,w3,w2,w48],[w50,w25,w0,w2,w9],[w25,w0,w51,w2,w9],[w28,w0,w2,w8,w70],[w50,w0,w74,w8,w9],[w27,w3,w2,w8,w70],[w50,w27,w2,w24,w9],[w27,w0,w3,w2,w48],[w53,w0,w2,w8,w75],[w0,w3,w8,w75,w54],[w67,w0,w3,w2,w9],[w67,w3,w2,w8,w9],[w28,w27,w2,w24,w9],[w67,w27,w3,w2,w9],[w67,w3,w2,w24,w9],[w53,w27,w2,w24,w9],[w27,w3,w24,w9,w54],[w27,w3,w2,w9,w47],[w76,w27,w3,w2,w9],[w53,w27,w2,w8,w64],[w27,w3,w8,w64,w54],[w77,w27,w3,w2,w64],[w27,w3,w2,w78,w9],[w79,w27,w3,w2,w58],[w53,w27,w0,w8,w54],[w53,w27,w0,w2,w58],[w27,w0,w3,w54,w58],[w27,w80,w3,w2,w9],[w28,w25,w2,w24,w9],[w28,w81,w2,w24,w9],[w28,w0,w34,w24,w9],[w28,w0,w24,w9,w54],[w28,w0,w2,w9,w47],[w76,w28,w0,w2,w9],[w53,w0,w8,w24,w54]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_0 : r5 true s22_T 4 s22_d_4_0 := yx0 (nl := 21) (nx := s22_x_3) (fx0 s22_P 35 [13893020511472712460,13963341129555427248,8938284828545108663,2273346927949712156,31776]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_1 : LLN := [[w53,w0,w2,w8,w47],[w0,w3,w8,w54,w47],[w0,w51,w69,w8,w9],[w0,w51,w2,w8,w70],[w0,w3,w69,w8,w70],[w53,w0,w2,w8,w70],[w0,w3,w8,w70,w54],[w25,w3,w2,w8,w70],[w55,w0,w2,w8,w70],[w0,w3,w8,w70,w56],[w37,w0,w3,w2,w48],[w53,w37,w0,w8,w54],[w53,w37,w0,w2,w58],[w0,w3,w8,w57,w9],[w37,w0,w3,w54,w58],[w0,w81,w59,w8,w9],[w0,w81,w2,w8,w48],[w0,w3,w59,w8,w48],[w28,w25,w0,w59,w9],[w28,w25,w0,w2,w48],[w28,w0,w2,w9,w48],[w53,w0,w2,w8,w48],[w0,w3,w8,w48,w54],[w28,w0,w2,w8,w48],[w28,w0,w2,w48],[w62,w0,w2,w8,w48],[w0,w3,w8,w48,w61],[w82,w28,w0,w2,w9],[w28,w25,w0,w83,w2],[w53,w25,w2,w8,w64],[w25,w3,w8,w64,w54],[w25,w60,w0,w2,w9],[w28,w25,w0,w34,w9],[w28,w25,w0,w9,w54],[w53,w25,w0,w8,w54],[w0,w63,w3,w8,w9],[w0,w81,w34,w8,w9],[w0,w34,w8,w9,w66],[w84,w0,w34,w8,w9],[w65,w28,w0,w8,w9],[w28,w0,w34,w9,w58],[w77,w28,w0,w34,w9],[w51,w4,w34,w8,w9],[w3,w4,w34,w8,w70],[w50,w51,w2,w8,w9],[w50,w3,w2,w8,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_1 : r5 true s22_T 4 s22_d_4_1 := yx0 (nl := 21) (nx := s22_x_3) (fx0 s22_P 70 [13387458727109241628,5957288976190298152,15255061750333918523,953561608831194037,7274355414111435835,6736746629341565474,17315370168994628085,8037159358229]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4 : LLN := (s22_d_4_0 ++ s22_d_4_1)
theorem s22_l_4 : r5 true s22_T 4 s22_d_4 := (r7 s22_l_4_0 s22_l_4_1)
def s22_x_4 := p9 s22_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_4 : 94 = s22_d_4.length := by decide +kernel
def s22_d_5_0 : LLN := [[w27,w3,w4,w2,w24,w9],[w37,w3,w4,w2,w24,w9],[w28,w0,w4,w2,w24,w9],[w0,w3,w72,w2,w24,w9],[w73,w0,w3,w2,w24,w9],[w3,w72,w2,w8,w24,w9],[w3,w72,w2,w24,w9],[w0,w3,w4,w2,w8,w70],[w37,w25,w3,w4,w2,w9],[w37,w51,w4,w2,w8,w9],[w37,w3,w71,w2,w8,w9],[w37,w3,w4,w69,w8,w9],[w37,w3,w4,w2,w8,w70],[w3,w4,w2,w8,w70],[w37,w3,w72,w2,w8,w9],[w0,w3,w4,w2,w8,w48],[w28,w25,w0,w4,w2,w9],[w25,w0,w3,w72,w2,w9],[w73,w25,w0,w3,w2,w9],[w3,w4,w2,w8,w48],[w37,w28,w0,w2,w8,w9],[w28,w0,w71,w2,w8,w9],[w28,w0,w4,w34,w8,w9],[w28,w0,w72,w2,w8,w9],[w28,w73,w0,w2,w8,w9],[w50,w0,w72,w2,w8,w9],[w50,w0,w2,w8,w9],[w73,w0,w51,w2,w8,w9],[w0,w51,w2,w8,w9],[w37,w27,w3,w2,w8,w9],[w50,w27,w0,w2,w8,w9],[w25,w27,w0,w3,w2,w9],[w0,w3,w2,w8,w9,w75],[w85,w0,w3,w2,w8,w9],[w27,w0,w3,w2,w24,w9],[w27,w3,w2,w8,w24,w9],[w27,w3,w2,w24,w9],[w27,w3,w2,w8,w9,w64],[w79,w27,w3,w2,w8,w9],[w28,w27,w0,w2,w8,w9],[w53,w27,w0,w2,w8,w9],[w27,w0,w3,w8,w9,w54],[w27,w0,w3,w2,w9,w58],[w77,w27,w0,w3,w2,w9],[w37,w0,w3,w2,w24,w9],[w25,w3,w2,w8,w24,w9],[w28,w0,w2,w8,w24,w9],[w28,w0,w2,w24,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : r5 true s22_T 5 s22_d_5_0 := yx0 (nl := 94) (nx := s22_x_4) (fx0 s22_P 216 [14391454582163901691,9583413151512639254,14605486934876880671,14535865513390317504,17018237251732752591,15068794294946090412,15834042192413187540,12813056576778909136,13599946371075081523,78269161337982397,13513907249013115757,3777995152804619,12789513861987862579,1805867912755993521,13821774686473293579,13889698289780576983,1118288859045611440,2382195227742043089,802439742331416879,12911577084298340623,12750305184798908656,17487744736553148171,8929255733168376724,17442209571579568369,2375280555981745474,1723213704007509]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 : LLN := [[w53,w0,w2,w8,w24,w9],[w0,w3,w8,w24,w9,w54],[w0,w3,w2,w8,w9,w47],[w76,w0,w3,w2,w8,w9],[w37,w0,w51,w2,w8,w9],[w37,w0,w3,w69,w8,w9],[w37,w0,w3,w2,w8,w70],[w0,w3,w2,w8,w9,w70],[w0,w3,w2,w8,w70],[w86,w0,w3,w2,w8,w9],[w37,w0,w3,w2,w8,w87],[w37,w25,w0,w3,w2,w9],[w37,w25,w3,w2,w8,w9],[w53,w37,w0,w2,w8,w9],[w37,w0,w3,w8,w9,w54],[w37,w0,w3,w2,w9,w58],[w77,w37,w0,w3,w2,w9],[w25,w0,w81,w2,w8,w9],[w25,w0,w3,w59,w8,w9],[w25,w0,w3,w2,w8,w48],[w0,w3,w2,w8,w9,w48],[w0,w3,w2,w8,w48],[w82,w0,w3,w2,w8,w9],[w25,w0,w83,w3,w2,w8],[w25,w3,w2,w8,w9,w64],[w79,w25,w3,w2,w8,w9],[w28,w25,w0,w2,w8,w9],[w28,w25,w0,w2,w9],[w53,w25,w0,w2,w8,w9],[w25,w0,w3,w8,w9,w54],[w28,w0,w81,w2,w8,w9],[w28,w0,w34,w8,w9],[w28,w18,w4,w34,w8,w9],[w28,w88,w4,w2,w8,w9],[w28,w51,w4,w2,w8,w9],[w28,w3,w4,w2,w8,w70],[w37,w3,w4,w34,w8,w9],[w3,w71,w4,w34,w8,w9],[w73,w3,w71,w2,w8,w9],[w3,w72,w4,w34,w8,w9],[w73,w3,w4,w34,w8,w9],[w3,w72,w4,w74,w8,w9],[w73,w50,w3,w2,w8,w9],[w37,w50,w3,w2,w8,w9],[w50,w3,w4,w74,w8,w9],[w51,w3,w72,w2,w8,w9],[w73,w3,w4,w69,w8,w9],[w73,w3,w4,w2,w8,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : r5 true s22_T 5 s22_d_5_1 := yx0 (nl := 94) (nx := s22_x_4) (fx0 s22_P 246 [1106801593643881451,4679538148788793859,1594200744472548911,17330687626163894319,3111885058663619490,13860724861315067805,4367873497779134158,11314602675854266269,16082088108558252472,9363760912783631103,17879225602988280095,17432070780197218307,4539979540954609171,4266019625441163699,2410538189645410892,3408163966245124159,15344813137609286591,4296983458121759551,4549414023646093343,3140117642231342077,12830681400503935503,17743993397675639796,142933280788455331,17441895809832710226,16212131705502257795,13483613543809621815,13904071934583189005,1085636831742326016,7282105974536064709,17433699487479083855,17361778219142839280,12076047029]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_2 : LLN := [[w27,w51,w3,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_2 : r5 true s22_T 5 s22_d_5_2 := yx0 (nl := 94) (nx := s22_x_4) (fx0 s22_P 2 [61681]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5 : LLN := (s22_d_5_0 ++ (s22_d_5_1 ++ s22_d_5_2))
theorem s22_l_5 : r5 true s22_T 5 s22_d_5 := (r7 s22_l_5_0 (r7 s22_l_5_1 s22_l_5_2))
def s22_x_5 := p9 s22_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_5 : 97 = s22_d_5.length := by decide +kernel
def s22_d_6 : LLN := [[w27,w0,w3,w4,w2,w8,w9],[w27,w3,w4,w2,w8,w9],[w0,w3,w4,w2,w8,w24,w9],[w3,w4,w2,w8,w24,w9],[w37,w0,w3,w4,w2,w8,w9],[w37,w3,w4,w2,w8,w9],[w25,w0,w3,w4,w2,w8,w9],[w25,w3,w4,w2,w8,w9],[w28,w0,w4,w2,w8,w9],[w0,w3,w72,w2,w8,w9],[w73,w0,w3,w2,w8,w9],[w27,w0,w3,w2,w8,w9],[w0,w3,w2,w8,w24,w9],[w37,w0,w3,w2,w8,w9],[w25,w0,w3,w2,w8,w9],[w28,w0,w2,w8,w9],[w28,w18,w4,w2,w8,w9],[w88,w18,w3,w4,w2,w8,w9],[w88,w3,w4,w2,w8,w9],[w73,w18,w3,w4,w2,w8,w9],[w37,w28,w3,w4,w2,w8,w9],[w28,w3,w71,w4,w2,w8,w9],[w3,w71,w4,w2,w8,w9],[w28,w3,w4,w34,w8,w9],[w3,w4,w34,w8,w9],[w28,w3,w72,w4,w2,w8,w9],[w28,w73,w3,w4,w2,w8,w9],[w50,w3,w72,w4,w2,w8,w9],[w50,w3,w4,w2,w8,w9],[w73,w3,w72,w2,w8,w9],[w37,w73,w3,w4,w2,w8,w9],[w73,w51,w3,w4,w2,w8,w9],[w51,w3,w4,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : r5 true s22_T 6 s22_d_6 := yx0 (nl := 97) (nx := s22_x_5) (fx0 s22_P 771 [6060604375703444343,13306354189088504133,7749564145817099153,5418165825115876587,16999959033753572126,4968953968187348145,1991229801341957963,13957437670338117722,5443520214708049018,8480876991628754386,1374918059381274555,15259279420323549491,3733821903445112790,12197080765581825715,10585343865909026706,18311422302419296107,3707435325752589537,3110598659495889167,18266267901143468305,3110582922687247031,14607356926830975539,1093708000103160767,2535638749771621904,1564361577805339486,16299378488679014897,3446861654008828721,6124912677645671486,11651378429183835088,2520843459050533919,1122797845148185391,2255154779945649650,17776850332083491572,5409792879301118784,17655524714368723761,10590266351389723506,6642539888462767554,15200294365885914965,8584691000908512815,13599948519727370076,4541299955951056069,17370783111848076273,14991292754635535155,17888143746400514731,9364126831432508051,17430825898262919455,14685464070815621043,17577550105625748468,12750218577677718240,3144070264165365279,1242477826246303774,2094052682092298481,1989763348341837825,2392278183619703063,10978598270312755848,6777692678059571227,14677788393919018160,10444301291910513484,1239709563758450458,795866233660181283,13671555230465723339,13604470332197963005,3318043522232880905,15806989283006409925,14761563569157681487,14756525542342779099,17084793654338828732,16208844628578997015,1093716580056674813,17362626807407639189,795768315959883093,13209330014295750562,3734042302364823728,17374363123243426609,3196190553962536897,13987962541569130939,6143386056263163762,13461740539579806484,2004656382656492001,557496]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := p9 s22_d_6
theorem s22_n_6 : 33 = s22_d_6.length := rfl
def s22_d_7 : LLN := [[w0,w3,w4,w2,w8,w9],[w0,w3,w2,w8,w9],[w13,w3,w2,w8,w9],[w18,w3,w4,w2,w8,w9],[w28,w3,w4,w2,w8,w9],[w3,w72,w4,w2,w8,w9],[w73,w3,w4,w2,w8,w9],[w3,w4,w2,w8,w44,w9],[w89,w3,w4,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : r5 true s22_T 7 s22_d_7 := yx0 (nl := 33) (nx := s22_x_6) (fx0 s22_P 421 [14465478637866049841,16239462179268577222,2513461994859860786,14065634659571806257,161570150774092602,15984631737767551488,6777937646846946229,436635864520646925,13704789180601659904,4328489206545254881,4646990450741971857,17974131999246467808,1661615042268833904,1982067739490750944,10884951259978200544,3978837139042436879,16212130521203931407,2500040686369313857,16171885061129214993,16172627659078988497,13342792251978288581,2176016089314619816,7159652357076849126,6655816544938110564,12326626929680786403,7159653719021564251,16405546788241813092,2172335975283105377,16185411384391353059,16145404762374807107,16588558654853488193,11186454684208807489,6121892888488244559,3906421877246001189,6149770098340287590,2181959128224906754,11188143439328069094,637213]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_x_7 := p9 s22_d_7
theorem s22_n_7 : 9 = s22_d_7.length := rfl
def s22_d_8 : LLN := [[w3,w4,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8 : r5 true s22_T 8 s22_d_8 := yx0 (nl := 9) (nx := s22_x_7) (fx0 s22_P 44 [1711650713877187579,4229833608018338076,1101627690569638908,9293194471945830648,2]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 9 := r9 s22_B s22_l_8 (by decide +kernel)

def s23_T : Nat := 8629028554568398784
def s23_R : LN := [0,1,2,3]
def s23_E : L3 := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : f6 s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List d5 := [(17361641481138401520,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ s ∈ s23_Z, d6 true s23_R s23_T s := rk0 (yq0 (w := 4) s23_B s8_B s8_L (by decide +kernel)) zNil
def s23_C : List (Nat × L3) := [(0,[])]
def s23_t : Tabs := (s23_C.map (pk0 true s23_Z),[],[],[6,7,9,10,12,14],[1,2,3,4,11,15])
def s23_PM : LN := [64,128,512,1024,4096,16384]
def s23_QM : LN := [2,4,8,16,2048,32768]
def s23_C16 := p9 s23_t.cuts
def s23_K16 := p9 (s23_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : zx0 true s23_R s23_T s23_E s23_t 1 1 63 6 6 64 1090785345 68719476735 s23_PM s23_QM s23_C16 s23_K16 := jx0 s23_B (mk0 s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_P : LLN := [[0]]
def s23_d_4 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : r5 true s23_T 4 s23_d_4 := yx0 (nl := 0) (nx := []) (fx0 s23_P 2 [1504]) s23_cfg (r6 true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := r9 s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 8608617220705612736
def s24_R : LN := [0,1,2,3,4]
def s24_E : L3 := [(0,18,19),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : f6 s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List d5 := [(6148914691236517205,4,[1,2,3,4],false),(11574427654092267680,4,[1,4,3],false),(93823560602965,3,[1,2,3],false),(14699973487531969536,3,[0,4,2],false),(71777214294589695,5,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ s ∈ s24_Z, d6 true s24_R s24_T s := rk0 (yq0 (w := 0) s24_B s17_B s17_L (by decide +kernel)) (rk0 (yq0 (w := 5) s24_B s18_B s18_L (by decide +kernel)) (rk0 (yq0 (w := 0) s24_B s9_B s9_L (by decide +kernel)) (rk0 (yq0 (w := 10) s24_B s5_B s5_L (by decide +kernel)) (rk0 (yq0 (w := 0) s24_B s23_B s23_L (by decide +kernel)) zNil))))
def s24_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,0,3)]),(4,[(0,1,2)]),(1,[(1,0,2)]),(4,[]),(4,[(2,2,3)])]
def s24_t : Tabs := (s24_C.map (pk0 true s24_Z),[],[[]],[6,7,8,9,12,14,15,16,17,18,20,25,26,29,30],[0,1,2,4,10,11,19,27,31])
def s24_PM : LN := [64,128,256,512,4096,16384,32768,65536,131072,262144,1048576,33554432,67108864,536870912,1073741824]
def s24_QM : LN := [1,2,4,16,1024,2048,524288,134217728,2147483648]
def s24_C16 := p9 s24_t.cuts
def s24_K16 := p9 (s24_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : zx0 true s24_R s24_T s24_E s24_t 9 9 511 15 9 512 (ofL [18049651735527937,144397213884223496,64]) (ofL [1152921504606846975,1152921504606846975,32767]) s24_PM s24_QM s24_C16 s24_K16 := jx0 s24_B (mk0 s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_P : LLN := [[1,3,2,0,7,11,9,10,13,14,5,12,6,15,4,16],[8]]
def s24_d_3 : LLN := [[w90,w4,w8,w91],[w92,w4,w2,w9],[w3,w93,w19,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : r5 true s24_T 3 s24_d_3 := yx0 (nl := 0) (nx := []) (fx0 s24_P 0 []) s24_cfg (r6 true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := p9 s24_d_3
theorem s24_n_3 : 3 = s24_d_3.length := rfl
def s24_d_4 : LLN := [[w94,w4,w2,w8,w9],[w90,w95,w4,w8,w9],[w90,w4,w2,w19,w9],[w3,w4,w8,w9,w91],[w96,w3,w4,w8,w9],[w97,w3,w4,w19,w9],[w98,w3,w4,w2,w9],[w3,w93,w4,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : r5 true s24_T 4 s24_d_4 := yx0 (nl := 3) (nx := s24_x_3) (fx0 s24_P 5 [349814]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := p9 s24_d_4
theorem s24_n_4 : 8 = s24_d_4.length := rfl
def s24_d_5 : LLN := [[w0,w4,w2,w8,w9],[w90,w4,w2,w8,w9],[w3,w95,w4,w8,w9],[w3,w4,w2,w19,w9],[w99,w3,w4,w2,w8,w9],[w97,w3,w4,w8,w9],[w3,w4,w2,w9,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : r5 true s24_T 5 s24_d_5 := yx0 (nl := 8) (nx := s24_x_4) (fx0 s24_P 95 [2459002852973163267,1306610917932458851,16258295374359298160,3105543179019033425,2307171357005252656,1230083109506748448,1143083282]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := p9 s24_d_5
theorem s24_n_5 : 7 = s24_d_5.length := rfl
def s24_d_6 : LLN := [[w3,w4,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : r5 true s24_T 6 s24_d_6 := yx0 (nl := 7) (nx := s24_x_5) (fx0 s24_P 44 [8287471050761973859,4918128988117794864,4918691932527405074]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := r9 s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 15353005397976864016
def s25_R : LN := [0,1,2,3]
def s25_E : L3 := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : f6 s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List d5 := [(17361641481138401520,3,[3,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ s ∈ s25_Z, d6 true s25_R s25_T s := rk0 (yq0 (w := 4) s25_B s5_B s5_L (by decide +kernel)) zNil
def s25_C : List (Nat × L3) := [(0,[])]
def s25_t : Tabs := (s25_C.map (pk0 true s25_Z),[],[],[4,8,10,14,15],[0,5,6,7,9,11,13])
def s25_PM : LN := [16,256,1024,16384,32768]
def s25_QM : LN := [1,32,64,128,512,2048,8192]
def s25_C16 := p9 s25_t.cuts
def s25_K16 := p9 (s25_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : zx0 true s25_R s25_T s25_E s25_t 1 1 127 5 7 128 270549121 34359738367 s25_PM s25_QM s25_C16 s25_K16 := jx0 s25_B (mk0 s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_P : LLN := [[0]]
def s25_d_4 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : r5 true s25_T 4 s25_d_4 := yx0 (nl := 0) (nx := []) (fx0 s25_P 2 [0]) s25_cfg (r6 true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := r9 s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 8603132461567997796
def s26_R : LN := [0,1,2,3]
def s26_E : L3 := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : f6 s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List d5 := [(17361641481138401520,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_Z_ok : ∀ s ∈ s26_Z, d6 true s26_R s26_T s := rk0 (yq0 (w := 4) s26_B s18_B s18_L (by decide +kernel)) zNil
def s26_C : List (Nat × L3) := [(0,[])]
def s26_t : Tabs := (s26_C.map (pk0 true s26_Z),[],[],[2,5,8,9,10,12],[0,1,3,4,7,11])
def s26_PM : LN := [4,32,256,512,1024,4096]
def s26_QM : LN := [1,2,8,16,128,2048]
def s26_C16 := p9 s26_t.cuts
def s26_K16 := p9 (s26_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : zx0 true s26_R s26_T s26_E s26_t 1 1 63 6 6 64 1090785345 68719476735 s26_PM s26_QM s26_C16 s26_K16 := jx0 s26_B (mk0 s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_P : LLN := [[0]]
def s26_d_4 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : r5 true s26_T 4 s26_d_4 := yx0 (nl := 0) (nx := []) (fx0 s26_P 2 [1504]) s26_cfg (r6 true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := r9 s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 9205498103099064256
def s27_R : LN := [0,1,2,3]
def s27_E : L3 := [(0,14,15),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : f6 s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List d5 := [(14757395258967641292,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_Z_ok : ∀ s ∈ s27_Z, d6 true s27_R s27_T s := rk0 (yq0 (w := 2) s27_B s8_B s8_L (by decide +kernel)) zNil
def s27_C : List (Nat × L3) := [(0,[])]
def s27_t : Tabs := (s27_C.map (pk0 true s27_Z),[],[],[6,7,10,11,12,13,14],[2,3,4,5,15])
def s27_PM : LN := [64,128,1024,2048,4096,8192,16384]
def s27_QM : LN := [4,8,16,32,32768]
def s27_C16 := p9 s27_t.cuts
def s27_K16 := p9 (s27_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : zx0 true s27_R s27_T s27_E s27_t 1 1 31 7 5 32 1108378657 34359738367 s27_PM s27_QM s27_C16 s27_K16 := jx0 s27_B (mk0 s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_P : LLN := [[0]]
def s27_d_4 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : r5 true s27_T 4 s27_d_4 := yx0 (nl := 0) (nx := []) (fx0 s27_P 2 [2272]) s27_cfg (r6 true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := r9 s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 6633903476450548752
def s28_R : LN := [0,1,2,3]
def s28_E : L3 := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s28_B : f6 s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List d5 := [(6148914691236517205,3,[1,3,2],false),(18374966859414961920,3,[0,2,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_Z_ok : ∀ s ∈ s28_Z, d6 true s28_R s28_T s := rk0 (yq0 (w := 0) s28_B s9_B s9_L (by decide +kernel)) (rk0 (yq0 (w := 8) s28_B s5_B s5_L (by decide +kernel)) zNil)
def s28_C : List (Nat × L3) := [(0,[]),(1,[])]
def s28_t : Tabs := (s28_C.map (pk0 true s28_Z),[],[[]],[4,11,14],[0,3,5,6,9,15])
def s28_PM : LN := [16,2048,16384]
def s28_QM : LN := [1,8,32,64,512,32768]
def s28_C16 := p9 s28_t.cuts
def s28_K16 := p9 (s28_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : zx0 true s28_R s28_T s28_E s28_t 2 2 63 3 6 64 4161 262143 s28_PM s28_QM s28_C16 s28_K16 := jx0 s28_B (mk0 s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_P : LLN := [[0,2,3,1]]
def s28_d_3 : LLN := [[w100,w4,w2,w8],[w3,w72,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : r5 true s28_T 3 s28_d_3 := yx0 (nl := 0) (nx := []) (fx0 s28_P 0 []) s28_cfg (r6 true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := p9 s28_d_3
theorem s28_n_3 : 2 = s28_d_3.length := rfl
def s28_d_4 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : r5 true s28_T 4 s28_d_4 := yx0 (nl := 2) (nx := s28_x_3) (fx0 s28_P 4 [12816]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := r9 s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 1517736233240892688
def s29_R : LN := [0,1,2,3]
def s29_E : L3 := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : f6 s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List d5 := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, d6 true s29_R s29_T s := zNil
def s29_C : List (Nat × L3) := []
def s29_t : Tabs := (s29_C.map (pk0 true s29_Z),[],[],[4,8,10],[0,2,5,6,9,14])
def s29_PM : LN := [16,256,1024]
def s29_QM : LN := [1,4,32,64,512,16384]
def s29_C16 := p9 s29_t.cuts
def s29_K16 := p9 (s29_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : zx0 true s29_R s29_T s29_E s29_t 0 0 63 3 6 64 4161 262143 s29_PM s29_QM s29_C16 s29_K16 := jx0 s29_B (mk0 s29_Z_ok (by decide)) (by decide +kernel)
def s29_P : LLN := []
def s29_d_3 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : r5 true s29_T 3 s29_d_3 := yx0 (nl := 0) (nx := []) (fx0 s29_P 0 []) s29_cfg (r6 true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := r9 s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 17583447147272270852
def s30_R : LN := [0,1,2,3]
def s30_E : L3 := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s30_B : f6 s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List d5 := [(6148914691236517205,3,[2,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ s ∈ s30_Z, d6 true s30_R s30_T s := rk0 (yq0 (w := 0) s30_B s9_B s9_L (by decide +kernel)) zNil
def s30_C : List (Nat × L3) := [(0,[])]
def s30_t : Tabs := (s30_C.map (pk0 true s30_Z),[],[],[2,10,12,14],[0,3,6,8,9])
def s30_PM : LN := [4,1024,4096,16384]
def s30_QM : LN := [1,8,64,256,512]
def s30_C16 := p9 s30_t.cuts
def s30_K16 := p9 (s30_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : zx0 true s30_R s30_T s30_E s30_t 1 1 31 4 5 32 33825 1048575 s30_PM s30_QM s30_C16 s30_K16 := jx0 s30_B (mk0 s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_P : LLN := [[0]]
def s30_d_3 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : r5 true s30_T 3 s30_d_3 := yx0 (nl := 0) (nx := []) (fx0 s30_P 1 [0]) s30_cfg (r6 true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := r9 s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 9185231595533533048
def s31_R : LN := [0,1,2,3]
def s31_E : L3 := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : f6 s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List d5 := [(12297829382473034410,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_Z_ok : ∀ s ∈ s31_Z, d6 true s31_R s31_T s := rk0 (yq0 (w := 1) s31_B s18_B s18_L (by decide +kernel)) zNil
def s31_C : List (Nat × L3) := [(0,[])]
def s31_t : Tabs := (s31_C.map (pk0 true s31_Z),[],[],[3,5,6,9,10,11,13,14],[1,2,7,15])
def s31_PM : LN := [8,32,64,512,1024,2048,8192,16384]
def s31_QM : LN := [2,4,128,32768]
def s31_C16 := p9 s31_t.cuts
def s31_K16 := p9 (s31_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : zx0 true s31_R s31_T s31_E s31_t 1 1 15 8 4 16 286331153 4294967295 s31_PM s31_QM s31_C16 s31_K16 := jx0 s31_B (mk0 s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_P : LLN := [[0]]
def s31_d_4 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : r5 true s31_T 4 s31_d_4 := yx0 (nl := 0) (nx := []) (fx0 s31_P 2 [1248]) s31_cfg (r6 true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := r9 s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 8680820740569200760
def s32_R : LN := [0,1,2]
def s32_E : L3 := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s32_B : f6 s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List d5 := []
theorem s32_Z_ok : ∀ s ∈ s32_Z, d6 true s32_R s32_T s := zNil
def s32_C : List (Nat × L3) := []
def s32_t : Tabs := (s32_C.map (pk0 true s32_Z),[],[[],[0]],[3,5,6],[1,2,7])
def s32_PM : LN := [8,32,64]
def s32_QM : LN := [2,4,128]
def s32_C16 := p9 s32_t.cuts
def s32_K16 := p9 (s32_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : zx0 true s32_R s32_T s32_E s32_t 0 0 7 3 3 8 73 511 s32_PM s32_QM s32_C16 s32_K16 := jx0 s32_B (mk0 s32_Z_ok (by decide)) (by decide +kernel)
def s32_P : LLN := [[0,3,1,2,5]]
def s32_d_1 : LLN := [[w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_1 : r5 true s32_T 1 s32_d_1 := yx0 (nl := 0) (nx := []) (fx0 s32_P 0 []) s32_cfg (r6 true s32_T 0) rfl rfl (by decide +kernel)
def s32_x_1 := p9 s32_d_1
theorem s32_n_1 : 1 = s32_d_1.length := rfl
def s32_d_2 : LLN := [[w0,w3,w2],[w0,w2],[w13,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_2 : r5 true s32_T 2 s32_d_2 := yx0 (nl := 1) (nx := s32_x_1) (fx0 s32_P 1 [0]) s32_cfg s32_l_1 s32_n_1 rfl (by decide +kernel)
def s32_x_2 := p9 s32_d_2
theorem s32_n_2 : 3 = s32_d_2.length := rfl
def s32_d_3 : LLN := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : r5 true s32_T 3 s32_d_3 := yx0 (nl := 3) (nx := s32_x_2) (fx0 s32_P 5 [274960]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := r9 s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 4557712368070573888
def s33_R : LN := [0,1,2,3]
def s33_E : L3 := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : f6 s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List d5 := [(6148914691236517205,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_Z_ok : ∀ s ∈ s33_Z, d6 true s33_R s33_T s := rk0 (yq0 (w := 0) s33_B s32_B s32_L (by decide +kernel)) zNil
def s33_C : List (Nat × L3) := [(0,[])]
def s33_t : Tabs := (s33_C.map (pk0 true s33_Z),[],[],[6,10,11,12,13],[2,3,4,7,14,15])
def s33_PM : LN := [64,1024,2048,4096,8192]
def s33_QM : LN := [4,8,16,128,16384,32768]
def s33_C16 := p9 s33_t.cuts
def s33_K16 := p9 (s33_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : zx0 true s33_R s33_T s33_E s33_t 1 1 63 5 6 64 17043521 1073741823 s33_PM s33_QM s33_C16 s33_K16 := jx0 s33_B (mk0 s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_P : LLN := [[0]]
def s33_d_4 : LLN := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : r5 true s33_T 4 s33_d_4 := yx0 (nl := 0) (nx := []) (fx0 s33_P 2 [2272]) s33_cfg (r6 true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := r9 s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 8646731035377097744
def s34_R : LN := [0,1,2,3,4]
def s34_E : L3 := [(0,4,5),(1,4,6),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : f6 s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List d5 := [(9838263505978427528,4,[2,3,4],false),(12249977906276641280,4,[2,1,4],false),(18374966859414961920,6,[0,2,1,4],false),(1085102592571150095,5,[0,1,3,4],false),(281470681808895,5,[0,1,2,3],false),(868082074056920076,4,[0,3,4],false),(17361641481138401520,5,[4,3,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_Z_ok : ∀ s ∈ s34_Z, d6 true s34_R s34_T s := rk0 (yq0 (w := 3) s34_B s13_B s13_L (by decide +kernel)) (rk0 (yq0 (w := 9) s34_B s13_B s13_L (by decide +kernel)) (rk0 (yq0 (w := 8) s34_B s14_B s14_L (by decide +kernel)) (rk0 (yq0 (w := 0) s34_B s27_B s27_L (by decide +kernel)) (rk0 (yq0 (w := 0) s34_B s28_B s28_L (by decide +kernel)) (rk0 (yq0 (w := 2) s34_B s8_B s8_L (by decide +kernel)) (rk0 (yq0 (w := 4) s34_B s25_B s25_L (by decide +kernel)) zNil))))))
def s34_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[(0,2,3)]),(3,[(0,1,2)]),(4,[(0,1,3)]),(5,[]),(1,[(1,0,2)]),(6,[(0,1,2)]),(4,[]),(3,[]),(6,[]),(2,[(2,2,3)]),(0,[(1,0,2)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(2,[])]
def s34_t : Tabs := (s34_C.map (pk0 true s34_Z),[],[[]],[4,11,14,16,19,21,22,23,24,25,26,29,30],[0,3,5,6,8,9,13,15,27,31])
def s34_PM : LN := [16,2048,16384,65536,524288,2097152,4194304,8388608,16777216,33554432,67108864,536870912,1073741824]
def s34_QM : LN := [1,8,32,64,256,512,8192,32768,134217728,2147483648]
def s34_C16 := p9 s34_t.cuts
def s34_K16 := p9 (s34_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : zx0 true s34_R s34_T s34_E s34_t 16 16 1023 13 10 1024 (ofL [1127000493261825,1127000493261825,1]) (ofL [1152921504606846975,1152921504606846975,1023]) s34_PM s34_QM s34_C16 s34_K16 := jx0 s34_B (mk0 s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_P : LLN := [[0,8,9,10,5,1,3,4,6,7,16,17,14,18,19,11],[15,13,2,12,20]]
def s34_d_4 : LLN := [[w99,w3,w72,w2,w101],[w3,w72,w4,w101,w54]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : r5 true s34_T 4 s34_d_4 := yx0 (nl := 0) (nx := []) (fx0 s34_P 0 []) s34_cfg (r6 true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := p9 s34_d_4
theorem s34_n_4 : 2 = s34_d_4.length := rfl
def s34_d_5 : LLN := [[w3,w72,w4,w2,w9,w101],[w102,w3,w72,w4,w2,w9],[w99,w3,w72,w2,w9],[w3,w72,w4,w9,w54]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : r5 true s34_T 5 s34_d_5 := yx0 (nl := 2) (nx := s34_x_4) (fx0 s34_P 31 [11531015290329543946,11058431330736424823,102]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := p9 s34_d_5
theorem s34_n_5 : 4 = s34_d_5.length := rfl
def s34_d_6 : LLN := [[w53,w3,w4,w2,w8,w9],[w3,w72,w4,w2,w9],[w99,w3,w4,w2,w8,w9],[w3,w4,w8,w9,w54],[w97,w3,w4,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : r5 true s34_T 6 s34_d_6 := yx0 (nl := 4) (nx := s34_x_5) (fx0 s34_P 102 [368734303140589057,11051921583400627713,10809402030937913974,5414226157409748539,4506574745783125,4481610694114455824,1288906991410101099,2169360922615866142,25253790177]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := p9 s34_d_6
theorem s34_n_6 : 5 = s34_d_6.length := rfl
def s34_d_7 : LLN := [[w3,w4,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : r5 true s34_T 7 s34_d_7 := yx0 (nl := 5) (nx := s34_x_6) (fx0 s34_P 42 [2350896942616158688,3098764293566738480,13047943123054043936,85]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := r9 s34_B s34_l_7 (by decide +kernel)

def stop_T : Nat := 4035002000821386994
def stop_R : LN := [0,1,2,3,4,5]
def stop_E : L3 := [(0,0,1),(1,1,3),(2,0,4),(3,2,10),(4,32,48),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : f6 stop_T stop_R stop_E = true := by decide +kernel
def stop_Z : List d5 := [(6148914691236517205,7,[5,1,3,4,2],false),(12297829382473034410,7,[2,4,3,1,5],true),(1085102592571150095,8,[1,5,0,3,4],false),(18374966859414961920,8,[5,1,0,4,2],false),(18446462603027742720,9,[1,3,0,5,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, d6 true stop_R stop_T s := rk0 (yq0 (w := 0) stop_B s2_B s2_L (by decide +kernel)) (rk0 (yq0 (w := 1) stop_B s7_B s7_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s11_B s11_L (by decide +kernel)) (rk0 (yq0 (w := 8) stop_B s20_B s20_L (by decide +kernel)) (rk0 (yq0 (w := 16) stop_B s22_B s22_L (by decide +kernel)) zNil))))
def stop_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def stop_t : Tabs := (stop_C.map (pk0 true stop_Z),[],[],[1,4,7,11,14,25,26,28,38,42,44,49,50,56],[0,3,18,24,33,34,40,43,46])
def stop_PM : LN := [2,16,128,2048,16384,33554432,67108864,268435456,274877906944,4398046511104,17592186044416,562949953421312,1125899906842624,72057594037927936]
def stop_QM : LN := [1,8,262144,16777216,8589934592,17179869184,1099511627776,8796093022208,70368744177664]
def stop_C16 := p9 stop_t.cuts
def stop_K16 := p9 (stop_t.kws.map kv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : zx0 true stop_R stop_T stop_E stop_t 5 5 511 14 9 512 (ofL [18049651735527937,144397213884223496]) (ofL [1152921504606846975,1152921504606846975,63]) stop_PM stop_QM stop_C16 stop_K16 := jx0 stop_B (mk0 stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_P : LLN := [[2,4,3,0,1]]
def stop_d_9 : LLN := [[w3,w4,w2,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : r5 true stop_T 9 stop_d_9 := yx0 (nl := 0) (nx := []) (fx0 stop_P 36 [4846791566947468099,16221439337215247171,266655153669]) stop_cfg (r6 true stop_T 8) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := r9 stop_B stop_l_9 (by decide +kernel)

def lr_T : Nat := 14411742072888164621
def lr_Z : List d5 := [(14106333703424951235,7,[3,5,4,0,1],false),(1080880403494997760,6,[5,0,4,1],false),(187647121205930,5,[2,3,1,5],true),(9838263505978427528,5,[5,3,4,2],false),(6124988953138320640,6,[5,4,1,2],false),(4919131752989213764,6,[5,4,2,3],false),(1085086035472220160,7,[1,3,0,5],false),(14757395255531667456,5,[3,0,2,4],false),(93823560602965,5,[5,1,3,2],false),(6148820867675914240,6,[1,3,2,5],false),(16557098929935,5,[5,1,0,3],false),(18374686483949813760,6,[1,5,0,2],false),(723401728380766730,6,[4,3,1,5],true),(217020518514230019,3,[5,4,0],false),(252645135,3,[1,3,0],false),(47851476196393130,4,[2,4,5,1],true),(4222189076152335,4,[1,0,5,4],false),(14757170082422194176,6,[0,3,5,2],false),(868082074056920076,5,[0,5,4,3],false),(12297829382473034410,7,[2,4,3,1,5],true),(18374966855136706560,5,[1,0,2,4],false),(6148914689804861440,5,[1,3,2,4],false),(281470681743360,5,[0,1,3,2],false),(280375465148160,6,[5,0,1,2],false),(1085102592571150095,8,[1,5,0,3,4],false),(281470681808895,8,[5,1,0,3,2],false),(18374966859414961920,8,[5,1,0,4,2],false),(14355442858917939,4,[5,4,0,2],false),(18446462603027742720,9,[1,3,0,5,2],false),(4294901760,4,[1,3,0,2],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_Z_ok : ∀ s ∈ lr_Z, d6 true stop_R stop_T s := rk0 (jz0 (src := 1) (dst := 2) stop_B s24_B s24_L (by decide +kernel)) (rk0 (yq0 (w := 8) stop_B s16_B s16_L (by decide +kernel)) (rk0 (yq0 (w := 1) stop_B s25_B s25_L (by decide +kernel)) (rk0 (yq0 (w := 3) stop_B s26_B s26_L (by decide +kernel)) (rk0 (yq0 (w := 8) stop_B s12_B s12_L (by decide +kernel)) (rk0 (yq0 (w := 2) stop_B s12_B s12_L (by decide +kernel)) (rk0 (yq0 (w := 16) stop_B s10_B s10_L (by decide +kernel)) (rk0 (yq0 (w := 34) stop_B s19_B s19_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s27_B s27_L (by decide +kernel)) (rk0 (yq0 (w := 16) stop_B s1_B s1_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s28_B s28_L (by decide +kernel)) (rk0 (yq0 (w := 24) stop_B s15_B s15_L (by decide +kernel)) (rk0 (yq0 (w := 1) stop_B s6_B s6_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s9_B s9_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s9_B s9_L (by decide +kernel)) (rk0 (yq0 (w := 1) stop_B s29_B s29_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s30_B s30_L (by decide +kernel)) (rk0 (yq0 (w := 18) stop_B s21_B s21_L (by decide +kernel)) (rk0 (yq0 (w := 2) stop_B s23_B s23_L (by decide +kernel)) (rk0 (yq0 (w := 1) stop_B s7_B s7_L (by decide +kernel)) (rk0 (yq0 (w := 40) stop_B s19_B s19_L (by decide +kernel)) (rk0 (yq0 (w := 32) stop_B s31_B s31_L (by decide +kernel)) (rk0 (yq0 (w := 32) stop_B s33_B s33_L (by decide +kernel)) (rk0 (yq0 (w := 8) stop_B s14_B s14_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s11_B s11_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s34_B s34_L (by decide +kernel)) (rk0 (yq0 (w := 8) stop_B s20_B s20_L (by decide +kernel)) (rk0 (yq0 (w := 0) stop_B s17_B s17_L (by decide +kernel)) (rk0 (yq0 (w := 16) stop_B s22_B s22_L (by decide +kernel)) (rk0 (yq0 (w := 16) stop_B s17_B s17_L (by decide +kernel)) zNil)))))))))))))))))))))))))))))
set_option maxRecDepth 16384 in
def lr_C : List (Nat × L3) := [(0,[(0,1,2),(1,5,4)]),(1,[(2,0,2),(2,4,3)]),(2,[(0,1,2)]),(3,[(0,0,2),(1,4,3)]),(4,[(0,0,1)]),(5,[]),(6,[(0,0,1),(1,0,3)]),(3,[(1,1,3)]),(5,[(0,0,1),(1,4,3)]),(5,[(0,0,1),(1,4,2)]),(7,[(1,0,3)]),(8,[(0,1,2)]),(4,[(0,0,1),(1,4,3)]),(9,[(0,2,3),(1,2,3)]),(7,[(1,1,2),(1,2,3)]),(10,[(0,1,3)]),(1,[(0,0,2),(1,4,3)]),(6,[(2,0,3),(0,0,1)]),(11,[(1,0,1),(0,0,1)]),(9,[(0,0,1)]),(3,[(0,0,2)]),(12,[(0,0,3),(0,1,2)]),(13,[]),(14,[]),(5,[(0,0,1),(3,0,2)]),(15,[]),(16,[(3,0,1)]),(17,[(1,0,3),(1,1,3)]),(5,[(1,2,3)]),(5,[(0,0,1)]),(18,[(0,1,2)]),(19,[(0,2,3),(0,1,4)]),(20,[(1,1,2),(1,2,3)]),(21,[(0,0,1)]),(17,[(0,1,2)]),(22,[(0,1,2)]),(17,[(1,0,3)]),(17,[(1,1,2)]),(17,[(1,0,3),(0,4,1)]),(3,[]),(5,[(0,2,3)]),(1,[(2,0,3),(3,4,1)]),(6,[(0,0,1),(0,0,2)]),(1,[(2,0,3)]),(17,[(1,0,2)]),(7,[(1,1,2)]),(0,[(0,1,2)]),(16,[]),(5,[(0,2,3),(1,2,3)]),(5,[(0,0,2),(0,0,1)]),(4,[(0,0,3),(0,0,1)]),(1,[(0,0,2)]),(19,[(0,1,4),(1,5,0)]),(1,[(0,0,1),(0,0,2)]),(6,[(0,0,1),(1,4,3)]),(22,[(0,1,2),(1,0,3)]),(6,[(2,0,3)]),(23,[(1,1,3)]),(4,[(0,0,1),(1,4,2)]),(17,[(1,0,1)]),(7,[(1,2,3)]),(21,[(0,0,1),(1,2,3)]),(11,[(1,0,1)]),(9,[(0,0,1),(3,2,3)]),(12,[(0,1,2),(1,2,3)]),(19,[(0,2,3)]),(12,[(0,1,2)]),(17,[(1,0,3),(0,4,2)]),(6,[(3,0,2),(0,2,3)]),(2,[]),(10,[]),(5,[(3,0,2)]),(6,[(0,0,2),(2,2,3)]),(18,[]),(20,[(1,1,2)]),(19,[]),(6,[(0,1,2),(2,2,3)]),(10,[(3,0,2)]),(17,[(1,1,3)]),(11,[(3,0,1)]),(20,[(1,2,3)]),(24,[(0,0,1),(0,5,2)]),(24,[(0,1,4),(0,0,2)]),(25,[(0,1,2),(1,5,4)]),(26,[(2,0,1)]),(7,[]),(25,[(0,1,3),(0,1,2)]),(19,[(0,1,4)]),(21,[]),(26,[(1,2,4),(0,0,3)]),(0,[]),(1,[(0,1,3)]),(24,[(0,0,3)]),(6,[(0,0,1)]),(4,[]),(26,[(1,2,4)]),(5,[(0,0,2)]),(4,[(0,0,3)]),(6,[(0,0,1),(0,2,3)]),(5,[(1,0,3)]),(25,[(0,1,3),(1,2,4)]),(27,[]),(24,[(0,1,4),(0,1,2)]),(6,[]),(25,[(1,2,4)]),(25,[(1,2,4),(1,0,1)]),(4,[(1,0,3)]),(5,[(0,0,3),(0,0,1)]),(25,[(0,1,3),(1,0,1)]),(28,[(2,0,3),(0,0,1)]),(20,[]),(24,[(0,0,2),(1,5,1)]),(6,[(0,0,2),(1,4,3)]),(9,[]),(12,[(0,0,3)]),(5,[(2,2,3)]),(24,[(0,1,2),(3,1,2)]),(24,[(0,1,4),(3,1,2)]),(6,[(0,0,1),(2,2,3)]),(24,[(0,0,1),(3,5,2)]),(24,[(3,0,2),(0,2,3)]),(24,[(0,1,3),(3,5,2)]),(12,[]),(17,[]),(25,[(1,0,1),(2,5,4)]),(6,[(2,2,3)]),(24,[(0,0,2)]),(22,[(1,0,3)]),(28,[(0,0,1),(0,0,2)]),(25,[(0,1,2)]),(12,[(0,1,3)]),(24,[(0,2,3)]),(24,[(0,1,2)]),(24,[]),(24,[(0,0,1)]),(29,[]),(1,[(0,0,1)]),(24,[(0,1,3)]),(25,[(0,2,3)]),(28,[(0,0,1),(1,2,3)]),(28,[(0,0,1),(1,5,2)]),(4,[(1,2,3)]),(26,[]),(25,[]),(5,[(0,0,3)]),(26,[(0,0,1)]),(28,[(0,0,1),(0,5,3)]),(28,[(0,0,1),(1,5,3)]),(25,[(0,1,3)]),(28,[(0,0,1),(0,1,3)]),(5,[(1,0,2)]),(25,[(1,0,1)]),(28,[(2,0,3)]),(24,[(3,1,2)]),(25,[(3,1,2)]),(25,[(3,0,2)]),(25,[(0,0,2)]),(28,[(0,0,1)]),(25,[(0,0,1)]),(28,[(0,0,3)]),(25,[(0,0,3)]),(6,[(0,1,3)]),(28,[(0,1,3)]),(28,[]),(17,[(0,1,2),(1,1,2)]),(26,[(0,0,3),(1,5,1)]),(23,[(1,2,3),(1,1,3)]),(20,[(1,0,3)]),(26,[(0,0,3)]),(19,[(1,2,4)]),(24,[(0,2,3),(1,5,1)]),(26,[(1,2,4),(1,1,4)]),(25,[(0,1,3),(1,1,4)]),(25,[(1,1,4),(0,5,3)]),(25,[(0,1,3),(1,5,4)]),(25,[(0,1,3),(0,0,3)]),(25,[(1,0,1),(0,5,3)]),(25,[(0,0,1),(1,2,4)]),(26,[(1,1,4)]),(26,[(0,0,1),(1,5,4)]),(6,[(0,0,3)])]
def lr_cuts : List CutV := lr_C.map (pk0 true lr_Z)
def lr_cuts16 := p9 lr_cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_cuts_ok : ∀ c ∈ lr_cuts, CutP true stop_R stop_T c := mk0 lr_Z_ok (by decide +kernel)
def lr_ch4s : List Ch4D := [(33,36,46,42),(3,11,43,42),(0,1,33,37),(3,6,43,58),(3,4,46,58),(0,1,3,11),(0,9,41,44),(32,48,16,17),(2,10,0,1),(2,48,16,17),(3,11,43,58),(33,36,32,42),(33,36,46,58),(33,37,46,36),(0,9,41,45),(3,6,46,58),(0,1,3,51),(3,6,2,10),(2,10,8,9),(3,11,43,15),(3,7,35,38),(0,10,43,14),(3,11,43,39),(2,10,40,42),(3,6,18,26),(33,37,35,38),(32,36,46,14),(0,10,40,42),(0,17,19,22),(3,9,41,44),(33,9,40,42),(3,11,41,42),(3,11,35,38),(33,37,41,44),(0,17,19,23),(0,17,19,11),(2,6,46,44),(33,9,41,45),(2,10,34,38),(3,9,41,45),(0,48,18,26),(33,9,41,44),(0,10,34,42),(0,10,34,38),(0,4,32,36),(0,4,34,38),(0,4,40,42),(0,1,33,49),(16,17,19,6),(0,1,3,6)]
def lr_ch4ms := p9 (lr_ch4s.map jg0)
def lr_perms : LLN := [[]]
def lr_MTs_m : LN := [0,19,33,35,43,46]
def lr_XTs_m : LN := [1,9,11,14,38,39,42,44,51]
def lr_PM_m : LN := [1,524288,8589934592,34359738368,8796093022208,70368744177664]
def lr_QM_m : LN := [2,512,2048,16384,274877906944,549755813888,4398046511104,17592186044416,2251799813685248]
def lr_bp_m : bb0 := (511,512,35253226045953,18014398509481983,lr_PM_m,lr_QM_m)
def lr_MTs_f : LN := [0,2,3,8,16,18,19,24,33,34,35,40,41,43,46,47,59,62]
def lr_XTs_f : LN := [1,4,6,9,10,11,14,15,17,23,26,27,28,30,39,42,45,48,50,51,54,55,56,57,58,60,61]
def lr_PM_f : LN := [1,4,8,256,65536,262144,524288,16777216,8589934592,17179869184,34359738368,1099511627776,2199023255552,8796093022208,70368744177664,140737488355328,576460752303423488,4611686018427387904]
def lr_QM_f : LN := [2,16,64,512,1024,2048,16384,32768,131072,8388608,67108864,134217728,268435456,1073741824,549755813888,4398046511104,35184372088832,281474976710656,1125899906842624,2251799813685248,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,1152921504606846976,2305843009213693952]
def lr_bp_f : bb0 := (134217727,134217728,(ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984]),(ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,63]),lr_PM_f,lr_QM_f)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_cfg : CfgR lr_T stop_T stop_R lr_MTs_m lr_XTs_m lr_bp_m lr_MTs_f lr_XTs_f lr_bp_f lr_ch4s lr_cuts lr_perms 50 231 lr_ch4ms lr_cuts16 := vc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lr_cuts_ok (by decide +kernel) rfl rfl
def lr_P : LLN := [[2,5,89,55,1,97,54,125,115,79,95,153,143,135,142,75],[73,59,72,56,183,53,52,116,145,57,150,192,124,83,92,70],[81,119,10,16,144,193,137,71,58,101,14,123,160,6,34,86],[102,104,60,184,69,66,64,187,138,78,231,80,236,173,65,233],[182,235,241,198,232,234,47,238,107,237,242,239,244,240,84,245],[243,250,77,248,246,148,249,247,18,149,252,275,253,255,256,257],[251,266,120,254,103,163,211,290,7,258,259,279,289,291,297,305],[269,270,272,176,262,263,277,62,280,288,298,309,267,274,28,264],[282,283,285,286,294,300,301,304,265,126,181,261,281,292,302,303],[311,268,260,284,296,306,318,325,271,82,194,49,276,287,299,307],[94,164,177,278,293,295,308,310,313,321,322,330,332,337,341,11],[273,172,312,316,319,331,333,12,314,315,323,324,334,335,110,132],[139,158,317,326,329,338,344,347,361,390,154,185,0,328,336,340],[74,131,151,320,342,343,345,346,218,51,67,327,354,363,364,368],[379,27,339,350,351,352,355,357,360,366,374,376,377,378,105,26],[152,8,9,348,349,93,356,358,359,362,367,369,370,381,387,394],[167,85,371,373,375,380,106,389,398,130,136]]
def lr_d_0_3 : LLN := [[w104,w105,w106,w103],[w104,w72,w106,w107],[w104,w108,w8,w109],[w104,w108,w110,w103],[w104,w108,w72,w109],[w104,w111,w112,w103],[w104,w4,w112,w109],[w104,w111,w107,w8],[w104,w105,w111,w103],[w104,w105,w4,w109],[w104,w4,w110,w107],[w104,w72,w111,w107]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_0_3 : qh0 0 lr_T 3 lr_d_0_3 := jc0 (nl_not := 0) (nl_bin := 0) (next_not := []) (next_bin := []) (nx_not := []) (nx_bin := []) (fx0 lr_P 0 []) lr_cfg (fun h => False.elim (Nat.lt_irrefl 0 h)) (fun _ => kh0 0 lr_T 2) rfl rfl rfl rfl (by decide +kernel)
def lr_x_0_3 := p9 lr_d_0_3
theorem lr_n_0_3 : 12 = lr_d_0_3.length := rfl
def lr_d_0_4 : LLN := [[w104,w113,w72,w41,w103],[w104,w113,w108,w72,w103],[w104,w113,w4,w112,w103],[w104,w113,w4,w107,w8],[w104,w113,w105,w4,w103],[w104,w113,w72,w4,w107],[w104,w114,w108,w8,w103],[w104,w114,w108,w72,w103],[w104,w114,w4,w112,w103],[w104,w114,w4,w107,w8],[w104,w114,w105,w4,w103],[w104,w114,w72,w4,w107],[w104,w72,w106,w43,w103],[w104,w111,w43,w8,w103],[w104,w4,w43,w8,w109],[w104,w4,w110,w43,w103],[w104,w72,w111,w43,w103],[w104,w72,w4,w43,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_0_4 : qh0 0 lr_T 4 lr_d_0_4 := jc0 (nl_not := 0) (nl_bin := 12) (next_not := []) (next_bin := lr_d_0_3) (nx_not := []) (nx_bin := lr_x_0_3) (fx0 lr_P 24 [1108160451754659837,8138601569996234993,1135172155256856335,17361411133605404916,6353439]) lr_cfg (fun h => False.elim (Nat.lt_irrefl 0 h)) (fun _ => lr_l_0_3) rfl lr_n_0_3 rfl rfl (by decide +kernel)
def lr_x_0_4 := p9 lr_d_0_4
theorem lr_n_0_4 : 18 = lr_d_0_4.length := rfl
def lr_d_0_5 : LLN := [[w104,w113,w0,w72,w2,w103],[w104,w113,w4,w43,w8,w103],[w104,w113,w72,w4,w43,w103],[w104,w114,w4,w43,w8,w103],[w104,w114,w72,w4,w43,w103],[w104,w3,w72,w106,w2,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_0_5 : qh0 0 lr_T 5 lr_d_0_5 := jc0 (nl_not := 0) (nl_bin := 18) (next_not := []) (next_bin := lr_d_0_4) (nx_not := []) (nx_bin := lr_x_0_4) (fx0 lr_P 20 [5907050632865439741,17590798396578395663,2288383997789609952,1442494765035768]) lr_cfg (fun h => False.elim (Nat.lt_irrefl 0 h)) (fun _ => lr_l_0_4) rfl lr_n_0_4 rfl rfl (by decide +kernel)
def lr_x_0_5 := p9 lr_d_0_5
theorem lr_n_0_5 : 6 = lr_d_0_5.length := rfl
def lr_d_0_6 : LLN := [[w104,w113,w3,w4,w2,w8,w103],[w104,w113,w3,w72,w4,w2,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_0_6 : qh0 0 lr_T 6 lr_d_0_6 := jc0 (nl_not := 0) (nl_bin := 6) (next_not := []) (next_bin := lr_d_0_5) (nx_not := []) (nx_bin := lr_x_0_5) (fx0 lr_P 4 [4466716768527]) lr_cfg (fun h => False.elim (Nat.lt_irrefl 0 h)) (fun _ => lr_l_0_5) rfl lr_n_0_5 rfl rfl (by decide +kernel)
def lr_d_1_2 : LLN := [[w115,w116,w103],[w117,w116,w103],[w118,w2,w119],[w118,w72,w120],[w121,w122,w119],[w121,w123,w119],[w124,w123,w119],[w115,w125,w126],[w115,w125,w127],[w115,w125,w128]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_2 : qh0 1 lr_T 2 lr_d_1_2 := jc0 (nl_not := 0) (nl_bin := 0) (next_not := []) (next_bin := []) (nx_not := []) (nx_bin := []) (fx0 lr_P 0 []) lr_cfg (fun _ => kh0 0 lr_T 2) (fun _ => kh0 1 lr_T 1) rfl rfl rfl rfl (by decide +kernel)
def lr_x_1_2 := p9 lr_d_1_2
theorem lr_n_1_2 : 10 = lr_d_1_2.length := rfl
def lr_d_1_3_0 : LLN := [[w104,w121,w43,w129],[w130,w121,w43,w116],[w105,w106,w116,w103],[w72,w106,w107,w116],[w108,w8,w116,w109],[w108,w110,w116,w103],[w108,w72,w116,w109],[w111,w112,w116,w103],[w4,w112,w116,w109],[w111,w107,w8,w116],[w105,w111,w116,w103],[w105,w4,w116,w109],[w131,w43,w116,w103],[w4,w110,w107,w116],[w72,w111,w107,w116],[w132,w43,w116,w103],[w124,w2,w43,w119],[w121,w133,w43,w119],[w124,w72,w43,w120],[w3,w121,w133,w116]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_3_0 : qh0 1 lr_T 3 lr_d_1_3_0 := jc0 (nl_not := 12) (nl_bin := 10) (next_not := lr_d_0_3) (next_bin := lr_d_1_2) (nx_not := lr_x_0_3) (nx_bin := lr_x_1_2) (fx0 lr_P 16 [1108160451754659837,18433830318165188849,45304343968026480]) lr_cfg (fun _ => lr_l_0_3) (fun _ => lr_l_1_2) lr_n_0_3 lr_n_1_2 rfl rfl (by decide +kernel)
def lr_d_1_3_1 : LLN := [[w118,w125,w9,w103],[w115,w125,w134,w103],[w118,w72,w2,w134],[w115,w2,w119,w103],[w115,w72,w120,w103],[w117,w72,w120,w103],[w135,w121,w2,w119],[w136,w121,w2,w119],[w136,w124,w2,w119],[w115,w125,w101,w103],[w115,w125,w137,w103],[w115,w125,w138,w103],[w115,w125,w139,w103],[w108,w72,w140,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_3_1 : qh0 1 lr_T 3 lr_d_1_3_1 := jc0 (nl_not := 12) (nl_bin := 10) (next_not := lr_d_0_3) (next_bin := lr_d_1_2) (nx_not := lr_x_0_3) (nx_bin := lr_x_1_2) (fx0 lr_P 13 [17946842305863618557,2288105755832815456,8688]) lr_cfg (fun _ => lr_l_0_3) (fun _ => lr_l_1_2) lr_n_0_3 lr_n_1_2 rfl rfl (by decide +kernel)
def lr_d_1_3 : LLN := (lr_d_1_3_0 ++ lr_d_1_3_1)
theorem lr_l_1_3 : qh0 1 lr_T 3 lr_d_1_3 := (zh0 lr_l_1_3_0 lr_l_1_3_1)
def lr_x_1_3 := p9 lr_d_1_3
theorem lr_n_1_3 : 34 = lr_d_1_3.length := rfl
def lr_d_1_4_0 : LLN := [[w113,w72,w41,w116,w103],[w104,w3,w72,w41,w103],[w104,w0,w72,w43,w103],[w113,w108,w72,w116,w103],[w104,w3,w108,w72,w103],[w113,w4,w112,w116,w103],[w104,w3,w4,w112,w103],[w113,w4,w107,w8,w116],[w104,w3,w4,w107,w8],[w113,w105,w4,w116,w103],[w104,w3,w105,w4,w103],[w113,w72,w4,w107,w116],[w104,w3,w72,w4,w107],[w114,w108,w8,w116,w103],[w104,w108,w43,w8,w103],[w114,w108,w72,w116,w103],[w104,w108,w72,w43,w103],[w114,w4,w112,w116,w103],[w104,w4,w112,w43,w103],[w114,w4,w107,w8,w116]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_4_0 : qh0 1 lr_T 4 lr_d_1_4_0 := jc0 (nl_not := 18) (nl_bin := 34) (next_not := lr_d_0_4) (next_bin := lr_d_1_3) (nx_not := lr_x_0_4) (nx_bin := lr_x_1_3) (fx0 lr_P 27 [4680383028073070077,17730461683549272591,1108164848995929872,143006746960445694,152878227549977615]) lr_cfg (fun _ => lr_l_0_4) (fun _ => lr_l_1_3) lr_n_0_4 lr_n_1_3 rfl rfl (by decide +kernel)
def lr_d_1_4_1 : LLN := [[w104,w4,w107,w43,w8],[w104,w4,w43,w141,w103],[w104,w4,w43,w142,w103],[w104,w72,w4,w43,w103],[w104,w4,w43,w143,w103],[w104,w4,w43,w144,w103],[w114,w105,w4,w116,w103],[w104,w105,w4,w43,w103],[w130,w121,w43,w125,w134],[w104,w121,w4,w43,w103],[w104,w72,w43,w103,w129],[w130,w72,w43,w116,w103],[w114,w72,w4,w107,w116],[w104,w72,w4,w107,w43],[w104,w72,w43,w145,w103],[w104,w72,w43,w14,w103],[w104,w72,w43,w146,w103],[w147,w72,w43,w116,w103],[w130,w121,w2,w43,w119],[w130,w121,w72,w43,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_4_1 : qh0 1 lr_T 4 lr_d_1_4_1 := jc0 (nl_not := 18) (nl_bin := 34) (next_not := lr_d_0_4) (next_bin := lr_d_1_3) (nx_not := lr_x_0_4) (nx_bin := lr_x_1_3) (fx0 lr_P 22 [17802712795925508639,18347473566324227472,2301607823869415312,10446978468114579961]) lr_cfg (fun _ => lr_l_0_4) (fun _ => lr_l_1_3) lr_n_0_4 lr_n_1_3 rfl rfl (by decide +kernel)
def lr_d_1_4_2 : LLN := [[w104,w3,w121,w2,w129],[w130,w3,w121,w2,w116],[w148,w3,w121,w2,w119],[w113,w149,w121,w2,w119],[w0,w110,w2,w119,w103],[w150,w72,w2,w119,w103],[w151,w72,w2,w119,w103],[w72,w106,w107,w8,w120],[w105,w106,w125,w134,w103],[w72,w106,w107,w125,w134],[w72,w106,w43,w116,w103],[w105,w106,w2,w119,w103],[w105,w72,w106,w120,w103],[w72,w106,w2,w107,w119],[w72,w4,w152,w107,w120],[w72,w106,w107,w120],[w72,w4,w107,w120,w153],[w105,w4,w8,w120,w109],[w108,w125,w8,w134,w109],[w108,w2,w8,w119,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_4_2 : qh0 1 lr_T 4 lr_d_1_4_2 := jc0 (nl_not := 18) (nl_bin := 34) (next_not := lr_d_0_4) (next_bin := lr_d_1_3) (nx_not := lr_x_0_4) (nx_bin := lr_x_1_3) (fx0 lr_P 17 [2279089759143206909,11597911712133497077,436674276724707259]) lr_cfg (fun _ => lr_l_0_4) (fun _ => lr_l_1_3) lr_n_0_4 lr_n_1_3 rfl rfl (by decide +kernel)
def lr_d_1_4_3 : LLN := [[w108,w72,w8,w120,w109],[w108,w110,w125,w134,w103],[w108,w72,w125,w134,w109],[w108,w110,w2,w119,w103],[w108,w72,w2,w119,w109],[w108,w72,w110,w120,w103],[w108,w72,w120,w109],[w111,w112,w125,w134,w103],[w4,w112,w125,w134,w109],[w111,w107,w125,w8,w134],[w111,w43,w8,w116,w103],[w4,w43,w8,w116,w109],[w111,w2,w112,w119,w103],[w4,w2,w112,w119,w109],[w72,w111,w112,w120,w103],[w72,w4,w112,w120,w109],[w111,w2,w107,w8,w119],[w4,w110,w107,w8,w120],[w72,w111,w107,w8,w120],[w105,w111,w125,w134,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_4_3 : qh0 1 lr_T 4 lr_d_1_4_3 := jc0 (nl_not := 18) (nl_bin := 34) (next_not := lr_d_0_4) (next_bin := lr_d_1_3) (nx_not := lr_x_0_4) (nx_bin := lr_x_1_3) (fx0 lr_P 23 [18306869693644862991,2243338108579745552,141317214218207473,17446665663551765519,462625]) lr_cfg (fun _ => lr_l_0_4) (fun _ => lr_l_1_3) lr_n_0_4 lr_n_1_3 rfl rfl (by decide +kernel)
def lr_d_1_4_4 : LLN := [[w105,w4,w125,w134,w109],[w124,w43,w125,w9,w103],[w131,w43,w125,w134,w103],[w72,w43,w154,w134,w103],[w4,w110,w107,w125,w134],[w72,w111,w107,w125,w134],[w4,w110,w43,w116,w103],[w72,w111,w43,w116,w103],[w72,w4,w43,w116,w109],[w105,w111,w2,w119,w103],[w105,w4,w2,w119,w109],[w105,w72,w111,w120,w103],[w105,w72,w4,w120,w109],[w72,w43,w155,w9,w103],[w124,w72,w2,w43,w134],[w121,w72,w133,w43,w134],[w131,w2,w43,w119,w103],[w72,w133,w43,w119,w103],[w72,w131,w43,w120,w103],[w4,w110,w2,w107,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_4_4 : qh0 1 lr_T 4 lr_d_1_4_4 := jc0 (nl_not := 18) (nl_bin := 34) (next_not := lr_d_0_4) (next_bin := lr_d_1_3) (nx_not := lr_x_0_4) (nx_bin := lr_x_1_3) (fx0 lr_P 36 [16858752411292073743,17374624549575979295,1148690718113861569,3404456821305340158,17883655550602822129,2518954252369928017,1179295]) lr_cfg (fun _ => lr_l_0_4) (fun _ => lr_l_1_3) lr_n_0_4 lr_n_1_3 rfl rfl (by decide +kernel)
def lr_d_1_4_5 : LLN := [[w72,w111,w2,w107,w119],[w72,w4,w110,w107,w120],[w72,w111,w107,w120],[w72,w132,w43,w120,w103],[w3,w121,w133,w125,w134],[w3,w72,w2,w156,w134],[w3,w131,w2,w116,w103],[w3,w72,w133,w116,w103],[w3,w132,w2,w116,w103],[w3,w124,w72,w2,w119],[w3,w121,w131,w2,w119],[w3,w121,w124,w2,w119],[w3,w124,w2,w119],[w3,w121,w2,w133,w119],[w3,w124,w72,w2,w120],[w3,w121,w72,w133,w120],[w115,w72,w125,w9,w103],[w115,w131,w125,w9,w103],[w115,w125,w9,w103],[w118,w72,w2,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_4_5 : qh0 1 lr_T 4 lr_d_1_4_5 := jc0 (nl_not := 18) (nl_bin := 34) (next_not := lr_d_0_4) (next_bin := lr_d_1_3) (nx_not := lr_x_0_4) (nx_bin := lr_x_1_3) (fx0 lr_P 29 [18066950903525667871,2261358003052818321,9366396453530845945,12709006373416990239,3410056088484025342,1]) lr_cfg (fun _ => lr_l_0_4) (fun _ => lr_l_1_3) lr_n_0_4 lr_n_1_3 rfl rfl (by decide +kernel)
def lr_d_1_4_6 : LLN := [[w115,w72,w2,w134,w103],[w108,w72,w2,w126,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_4_6 : qh0 1 lr_T 4 lr_d_1_4_6 := jc0 (nl_not := 18) (nl_bin := 34) (next_not := lr_d_0_4) (next_bin := lr_d_1_3) (nx_not := lr_x_0_4) (nx_bin := lr_x_1_3) (fx0 lr_P 5 [1212911518216694]) lr_cfg (fun _ => lr_l_0_4) (fun _ => lr_l_1_3) lr_n_0_4 lr_n_1_3 rfl rfl (by decide +kernel)
def lr_d_1_4 : LLN := ((lr_d_1_4_0 ++ (lr_d_1_4_1 ++ lr_d_1_4_2)) ++ ((lr_d_1_4_3 ++ lr_d_1_4_4) ++ (lr_d_1_4_5 ++ lr_d_1_4_6)))
theorem lr_l_1_4 : qh0 1 lr_T 4 lr_d_1_4 := (zh0 (zh0 lr_l_1_4_0 (zh0 lr_l_1_4_1 lr_l_1_4_2)) (zh0 (zh0 lr_l_1_4_3 lr_l_1_4_4) (zh0 lr_l_1_4_5 lr_l_1_4_6)))
def lr_x_1_4 := p9 lr_d_1_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_1_4 : 122 = lr_d_1_4.length := by decide +kernel
def lr_d_1_5_0 : LLN := [[w113,w72,w41,w125,w134,w103],[w113,w72,w2,w41,w119,w103],[w113,w72,w41,w120,w103],[w114,w0,w72,w2,w119,w103],[w157,w0,w72,w2,w119,w103],[w113,w0,w72,w2,w116,w103],[w104,w0,w3,w72,w2,w103],[w158,w0,w72,w2,w119,w103],[w113,w0,w121,w2,w119,w103],[w159,w3,w72,w2,w120,w103],[w113,w105,w4,w8,w120,w103],[w113,w108,w2,w8,w119,w103],[w113,w108,w72,w8,w120,w103],[w113,w108,w72,w125,w134,w103],[w113,w108,w72,w2,w119,w103],[w113,w108,w72,w120,w103],[w113,w4,w112,w125,w134,w103],[w113,w4,w107,w125,w8,w134],[w113,w4,w43,w8,w116,w103],[w114,w3,w4,w8,w116,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_0 : qh0 1 lr_T 5 lr_d_1_5_0 := jc0 (nl_not := 6) (nl_bin := 122) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (fx0 lr_P 39 [15471758863943716822,18265780890703299327,15208087765791608590,1004919404062080381,1084922945127190307,17451694369857802490,790288]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_1 : LLN := [[w104,w3,w4,w43,w8,w103],[w113,w4,w2,w112,w119,w103],[w113,w72,w4,w112,w120,w103],[w113,w4,w2,w107,w8,w119],[w113,w72,w4,w107,w8,w120],[w113,w105,w4,w125,w134,w103],[w113,w72,w4,w107,w125,w134],[w113,w72,w4,w43,w116,w103],[w114,w3,w72,w4,w116,w103],[w104,w3,w72,w4,w43,w103],[w113,w105,w4,w2,w119,w103],[w113,w105,w72,w4,w120,w103],[w113,w72,w4,w107,w120,w103],[w113,w72,w4,w2,w107,w119],[w113,w72,w4,w107,w120],[w114,w105,w4,w8,w120,w103],[w114,w108,w125,w8,w134,w103],[w114,w108,w2,w8,w119,w103],[w114,w108,w72,w8,w120,w103],[w114,w108,w72,w125,w134,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_1 : qh0 1 lr_T 5 lr_d_1_5_1 := jc0 (nl_not := 6) (nl_bin := 122) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (fx0 lr_P 56 [1081424726511712527,18388443298324792305,1140521345679626118,17364207951738257663,17730514451511177631,13628444767132405585,13526367902208338877,12370245725550642426,3391757248078151231,8009072628906004988,37369]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_2 : LLN := [[w114,w108,w72,w2,w119,w103],[w114,w108,w72,w120,w103],[w104,w72,w4,w43,w8,w103],[w114,w4,w112,w125,w134,w103],[w114,w4,w107,w125,w8,w134],[w104,w4,w43,w125,w8,w103],[w114,w4,w43,w8,w116,w103],[w104,w4,w43,w8,w116,w103],[w104,w4,w43,w8,w103],[w114,w4,w2,w112,w119,w103],[w114,w72,w4,w112,w120,w103],[w114,w4,w2,w107,w8,w119],[w114,w72,w4,w107,w8,w120],[w104,w4,w43,w8,w119,w103],[w104,w4,w43,w8,w120,w103],[w147,w72,w43,w8,w120,w103],[w114,w105,w4,w125,w134,w103],[w130,w121,w43,w125,w9,w103],[w130,w72,w43,w125,w134,w103],[w114,w72,w4,w107,w125,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_2 : qh0 1 lr_T 5 lr_d_1_5_2 := jc0 (nl_not := 6) (nl_bin := 122) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (fx0 lr_P 65 [13357583350356179279,17600082686259223478,18036777915197419921,3887410563423219553,11597383762496844063,17667535542700602127,6864603072374792177,5744048988952731466,6901479262385037808,15563718976587383541,17906285701154144159,163]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_3 : LLN := [[w160,w72,w4,w43,w139,w103],[w104,w72,w4,w43,w125,w103],[w104,w72,w4,w43,w134,w103],[w114,w72,w4,w43,w116,w103],[w104,w72,w4,w43,w116,w103],[w104,w72,w4,w43,w103],[w114,w105,w4,w2,w119,w103],[w114,w105,w72,w4,w120,w103],[w130,w72,w43,w161,w9,w103],[w130,w121,w72,w2,w43,w134],[w130,w72,w2,w43,w119,w103],[w130,w72,w43,w120,w103],[w114,w72,w4,w107,w120,w103],[w114,w72,w4,w2,w107,w119],[w114,w72,w4,w107,w120],[w104,w72,w4,w2,w43,w103],[w104,w72,w4,w43,w119,w103],[w104,w72,w4,w43,w120,w103],[w147,w72,w43,w120,w103],[w104,w3,w4,w2,w141,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_3 : qh0 1 lr_T 5 lr_d_1_5_3 := jc0 (nl_not := 6) (nl_bin := 122) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (fx0 lr_P 86 [10331536062592176880,11815509469897405943,3435423047525420801,9940657164636878334,63041596261858927,17922232797428138739,11468962562162638834,13371024534690288638,17960085657115818682,9153560421838203747,15327995540822533114,17393740390753838843,12370008249550041300,1039293374208]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_4 : LLN := [[w104,w3,w4,w2,w143,w103],[w104,w3,w4,w2,w144,w103],[w130,w3,w121,w2,w125,w134],[w104,w3,w121,w4,w2,w103],[w130,w3,w72,w2,w162,w134],[w104,w3,w72,w2,w103,w129],[w130,w3,w72,w2,w116,w103],[w104,w3,w72,w2,w145,w103],[w104,w3,w72,w2,w146,w103],[w147,w3,w72,w2,w116,w103],[w130,w3,w121,w72,w2,w119],[w113,w3,w121,w2,w119,w129],[w130,w3,w121,w2,w119],[w130,w3,w121,w72,w2,w120],[w113,w163,w121,w4,w2,w119],[w113,w0,w72,w2,w126,w164],[w3,w72,w165,w125,w9,w103],[w0,w72,w110,w2,w134,w103],[w150,w72,w2,w134,w103],[w105,w106,w125,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_4 : qh0 1 lr_T 5 lr_d_1_5_4 := jc0 (nl_not := 6) (nl_bin := 122) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (fx0 lr_P 54 [17816225774499459631,431958034596323189,17960331101329685855,6847634263124183923,9042424273653680630,4674591258611153311,7204809124951839732,8019788286074017599,285906827696651457]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_5 : LLN := [[w72,w106,w107,w125,w9,w103],[w72,w106,w43,w125,w134,w103],[w105,w72,w106,w2,w134,w103],[w72,w106,w2,w107,w134],[w72,w106,w2,w43,w119,w103],[w3,w4,w110,w2,w119,w103],[w72,w106,w43,w120,w103],[w4,w107,w8,w120,w166],[w4,w106,w107,w8,w120],[w4,w107,w8,w120,w153],[w105,w4,w2,w8,w134,w109],[w108,w125,w8,w9,w103,w109],[w108,w72,w2,w8,w134,w109],[w108,w110,w125,w9,w103],[w108,w72,w125,w9,w103,w109],[w108,w72,w110,w2,w134,w103],[w108,w72,w2,w134,w109],[w108,w4,w8,w120,w109],[w111,w112,w125,w9,w103],[w4,w112,w125,w9,w103,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_5 : qh0 1 lr_T 5 lr_d_1_5_5 := jc0 (nl_not := 6) (nl_bin := 122) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (fx0 lr_P 75 [7016559798048866171,14438491985219481663,1582258276668326116,12730292919324571743,12375255729942805178,1057084740108795227,18320460747323912815,2735851285574139667,8019949934447294831,13683047547940939513,16999889761448640427,967518629977931]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_6 : LLN := [[w111,w107,w125,w8,w9,w103],[w111,w43,w125,w8,w134,w103],[w4,w43,w125,w8,w134,w109],[w72,w111,w2,w112,w134,w103],[w72,w4,w2,w112,w134,w109],[w4,w110,w2,w107,w8,w134],[w72,w111,w2,w107,w8,w134],[w111,w2,w43,w8,w119,w103],[w4,w2,w43,w8,w119,w109],[w4,w110,w43,w8,w120,w103],[w72,w111,w43,w8,w120,w103],[w72,w4,w43,w8,w120,w109],[w105,w111,w125,w9,w103],[w105,w4,w125,w9,w103,w109],[w72,w131,w43,w125,w9,w103],[w131,w43,w125,w9,w103],[w72,w43,w125,w154,w9,w103],[w72,w43,w154,w9,w103],[w4,w110,w107,w125,w9,w103],[w72,w111,w107,w125,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_6 : qh0 1 lr_T 5 lr_d_1_5_6 := jc0 (nl_not := 6) (nl_bin := 122) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (fx0 lr_P 62 [4590569141500006219,5043819608628222449,18117882329014137919,8018091028407152548,5744043103445041908,2590519643262108667,14337137665092598367,10087707539634741227,17138157146433241067,9183389318368065311,36498565117]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_7 : LLN := [[w4,w110,w43,w125,w134,w103],[w72,w111,w43,w125,w134,w103],[w72,w4,w43,w125,w134,w109],[w105,w72,w111,w2,w134,w103],[w105,w72,w4,w2,w134,w109],[w124,w72,w2,w43,w9,w103],[w121,w72,w133,w43,w9,w103],[w72,w131,w2,w43,w134,w103],[w72,w133,w43,w134,w103],[w72,w4,w110,w2,w107,w134],[w72,w111,w2,w107,w134],[w4,w110,w2,w43,w119,w103],[w72,w111,w2,w43,w119,w103],[w72,w4,w2,w43,w119,w109],[w72,w4,w110,w43,w120,w103],[w72,w111,w43,w120,w103],[w72,w4,w43,w120,w109],[w4,w111,w112,w8,w120,w103],[w4,w112,w8,w120,w109],[w4,w107,w8,w120,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_7 : qh0 1 lr_T 5 lr_d_1_5_7 := jc0 (nl_not := 6) (nl_bin := 122) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (fx0 lr_P 93 [9798081230894789215,11060658137694862175,17680949615702703215,6879240386485649382,17343317053075556604,11517948968524427223,5546745474464516338,9189579093979954815,17964779730435630282,8045675647075385208,17969287166487930622,13455261088262090519,13523069429725264859,16425823822088418111,13536657608453503583,775610]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_8 : LLN := [[w4,w111,w107,w8,w120],[w104,w3,w4,w167,w8,w103],[w3,w124,w2,w125,w9,w103],[w3,w121,w133,w125,w9,w103],[w3,w72,w2,w156,w9,w103],[w3,w131,w2,w125,w134,w103],[w3,w72,w133,w125,w134,w103],[w3,w72,w2,w154,w134,w103],[w3,w72,w106,w2,w116,w103],[w104,w3,w72,w4,w167,w103],[w3,w72,w133,w161,w9,w103],[w3,w72,w2,w155,w9,w103],[w3,w121,w124,w72,w2,w134],[w3,w124,w72,w2,w134],[w3,w121,w72,w131,w2,w134],[w3,w121,w72,w2,w133,w134],[w3,w72,w131,w2,w119,w103],[w3,w131,w2,w119,w103],[w3,w72,w2,w133,w119,w103],[w3,w72,w131,w2,w120,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_8 : qh0 1 lr_T 5 lr_d_1_5_8 := jc0 (nl_not := 6) (nl_bin := 122) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (fx0 lr_P 59 [9159947498617285547,10315492125670844663,6850254993920862450,14528385841644501713,7851075946365830642,9868371177938483871,4034605827568603019,2878784272003817119,11504721840420901087,65850299414657214]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_9 : LLN := [[w3,w72,w133,w120,w103],[w3,w72,w132,w2,w120,w103],[w108,w72,w2,w101,w103,w109],[w4,w110,w43,w125,w139,w103],[w72,w131,w43,w154,w9,w103],[w115,w72,w131,w2,w9,w103],[w115,w72,w2,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_9 : qh0 1 lr_T 5 lr_d_1_5_9 := jc0 (nl_not := 6) (nl_bin := 122) (next_not := lr_d_0_5) (next_bin := lr_d_1_4) (nx_not := lr_x_0_5) (nx_bin := lr_x_1_4) (fx0 lr_P 23 [12644684502087105167,9587592681827203002,14481413521384214002,1006643438042173663,634757]) lr_cfg (fun _ => lr_l_0_5) (fun _ => lr_l_1_4) lr_n_0_5 lr_n_1_4 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def lr_d_1_5 : LLN := (((lr_d_1_5_0 ++ lr_d_1_5_1) ++ (lr_d_1_5_2 ++ (lr_d_1_5_3 ++ lr_d_1_5_4))) ++ ((lr_d_1_5_5 ++ lr_d_1_5_6) ++ (lr_d_1_5_7 ++ (lr_d_1_5_8 ++ lr_d_1_5_9))))
set_option maxRecDepth 16384 in
theorem lr_l_1_5 : qh0 1 lr_T 5 lr_d_1_5 := (zh0 (zh0 (zh0 lr_l_1_5_0 lr_l_1_5_1) (zh0 lr_l_1_5_2 (zh0 lr_l_1_5_3 lr_l_1_5_4))) (zh0 (zh0 lr_l_1_5_5 lr_l_1_5_6) (zh0 lr_l_1_5_7 (zh0 lr_l_1_5_8 lr_l_1_5_9))))
def lr_x_0_6 := p9 lr_d_0_6
theorem lr_n_0_6 : 2 = lr_d_0_6.length := rfl
def lr_x_1_5 := p9 lr_d_1_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_1_5 : 187 = lr_d_1_5.length := by decide +kernel
def lr_d_1_6_0 : LLN := [[w113,w72,w41,w125,w9,w103],[w113,w72,w2,w41,w134,w103],[w113,w4,w41,w8,w120,w103],[w168,w3,w72,w2,w125,w9,w103],[w114,w0,w72,w2,w134,w103],[w157,w0,w72,w2,w134,w103],[w113,w0,w72,w2,w125,w134,w103],[w113,w0,w72,w2,w119,w103],[w113,w0,w72,w2,w120,w103],[w159,w3,w4,w2,w8,w120,w103],[w113,w105,w4,w2,w8,w134,w103],[w113,w108,w72,w2,w8,w134,w103],[w113,w108,w72,w125,w9,w103],[w113,w108,w72,w2,w9,w103,w164],[w113,w108,w72,w2,w134,w103],[w113,w108,w4,w8,w120,w103],[w113,w4,w112,w125,w9,w103],[w113,w4,w107,w125,w8,w9,w103],[w113,w4,w43,w125,w8,w134,w103],[w114,w3,w4,w125,w8,w134,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_0 : qh0 1 lr_T 6 lr_d_1_6_0 := jc0 (nl_not := 2) (nl_bin := 187) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (fx0 lr_P 167 [13240229770042272635,18259391821108461239,8953434445558092020,4587949123263220404,791155083399086332,5184381374361942719,11477357422707067830,17752283718468018417,14581736180195319704,4688053521086477506,1220509878367563484,5095457681850151996,13911404052900428971,5120448062223483843,13240219103306735839,13493648634909998807,14132033897468538516,13167042871138843571,13339470758526873846,2242320240494173882,18167345391017140060,1643847553]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_1 : LLN := [[w113,w72,w4,w2,w112,w134,w103],[w113,w72,w4,w2,w107,w8,w134],[w113,w4,w2,w43,w8,w119,w103],[w114,w3,w4,w2,w8,w119,w103],[w113,w72,w4,w43,w8,w120,w103],[w114,w3,w72,w4,w8,w120,w103],[w113,w105,w4,w125,w9,w103],[w113,w72,w4,w107,w125,w9,w103],[w113,w72,w4,w43,w125,w134,w103],[w114,w3,w72,w4,w125,w134,w103],[w113,w105,w72,w4,w2,w134,w103],[w113,w72,w4,w2,w107,w9,w164],[w113,w72,w4,w2,w169,w9,w103],[w113,w72,w4,w2,w107,w134,w103],[w113,w72,w4,w2,w107,w134],[w113,w72,w4,w2,w43,w119,w103],[w114,w3,w72,w4,w2,w119,w103],[w113,w72,w4,w43,w120,w103],[w114,w3,w72,w4,w120,w103],[w113,w170,w4,w43,w8,w120,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_1 : qh0 1 lr_T 6 lr_d_1_6_1 := jc0 (nl_not := 2) (nl_bin := 187) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (fx0 lr_P 151 [3895034440970453494,15862513720479736031,18220582224694214415,1093543751038934909,17294437277524537847,16957775860331967687,16957550547950403563,17732910542013543157,17410884222832418610,4541303184549445618,16114993017169558441,18139034856745976672,15347067691852910402,16353730257481797500,17508323534596338767,7710235678167729840,10519206680658704048,21761138927905707,14410310203716144048,17506881594278038655,1607171237260203]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_2 : LLN := [[w114,w3,w170,w4,w8,w120,w103],[w113,w4,w112,w8,w120,w103],[w113,w4,w107,w8,w120,w103],[w113,w4,w107,w8,w120],[w113,w4,w43,w141,w8,w120,w103],[w114,w3,w4,w141,w8,w120,w103],[w114,w105,w4,w2,w8,w134,w103],[w114,w108,w125,w8,w9,w103],[w114,w108,w72,w2,w8,w134,w103],[w114,w108,w72,w125,w9,w103],[w114,w108,w72,w2,w9,w103,w164],[w114,w108,w72,w2,w134,w103],[w114,w108,w4,w8,w120,w103],[w130,w72,w43,w125,w8,w9,w103],[w114,w4,w112,w125,w9,w103],[w114,w4,w107,w125,w8,w9,w103],[w160,w4,w43,w125,w8,w9,w103],[w114,w4,w43,w125,w8,w134,w103],[w114,w4,w2,w107,w8,w9,w164],[w114,w4,w2,w169,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_2 : qh0 1 lr_T 6 lr_d_1_6_2 := jc0 (nl_not := 2) (nl_bin := 187) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (fx0 lr_P 170 [3264054130195613680,1366578492384161211,6754092934752028084,6605474038229405629,12658417178707686836,6754095126747143095,13455998273306604703,661763456717142709,16090375231188655979,16047560188549922560,5713727536217325246,12994000238127917553,13400377676921290430,13018327559198491883,18040500453812861259,4383680563962430664,12352155225514524603,12996117782867787709,15762506314124579834,6390417469365730994,15618768236587405086,17393428622037996278,52833664809367060]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_3 : LLN := [[w114,w72,w4,w2,w112,w134,w103],[w114,w72,w4,w2,w107,w8,w134],[w114,w4,w2,w43,w8,w119,w103],[w114,w72,w4,w43,w8,w120,w103],[w114,w105,w4,w125,w9,w103],[w130,w72,w43,w125,w9,w103],[w114,w72,w4,w107,w125,w9,w103],[w160,w72,w4,w43,w125,w9,w103],[w114,w72,w4,w43,w125,w134,w103],[w114,w105,w72,w4,w2,w134,w103],[w130,w121,w72,w2,w43,w9,w103],[w114,w72,w4,w2,w107,w9,w164],[w114,w72,w4,w2,w169,w9,w103],[w130,w72,w2,w43,w134,w103],[w114,w72,w4,w2,w107,w134,w103],[w114,w72,w4,w2,w107,w134],[w114,w72,w4,w2,w43,w119,w103],[w114,w72,w4,w43,w120,w103],[w114,w170,w4,w43,w8,w120,w103],[w130,w4,w43,w8,w120,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_3 : qh0 1 lr_T 6 lr_d_1_6_3 := jc0 (nl_not := 2) (nl_bin := 187) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (fx0 lr_P 199 [1584492197942325679,17748498047061130175,18104301167561268427,17496723136409063379,4710576073816289259,4248349097103541839,15428767940767298901,18353487878287179439,4579012810515591291,10088558994886954225,17746185806846098735,17964791814983675788,4554250208847450106,18320514877266791423,10057311388259039908,1436823790573688239,5491563324655336271,17637726507247125674,14050028301331783468,8954277272251321423,9358441504617427423,16072308671503086576,7710868309670560129,13352978553201482672,13509755147956517818,12996189769225729119,203465382813618677,16571752030519676843,4045841240863583]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_4 : LLN := [[w114,w4,w112,w8,w120,w103],[w114,w4,w107,w8,w120,w103],[w114,w4,w107,w8,w120],[w114,w4,w43,w141,w8,w120,w103],[w147,w4,w43,w8,w120,w103],[w113,w4,w171,w8,w120,w103],[w172,w3,w4,w2,w8,w120,w103],[w113,w4,w173,w8,w120,w103],[w157,w3,w4,w2,w8,w119,w103],[w104,w3,w72,w4,w2,w8,w103],[w104,w3,w4,w2,w125,w8,w103],[w113,w3,w4,w2,w8,w116,w103],[w104,w3,w4,w2,w8,w116,w103],[w104,w3,w4,w2,w8,w103],[w113,w3,w4,w2,w141,w119,w103],[w158,w3,w4,w2,w8,w119,w103],[w104,w3,w4,w2,w8,w119,w103],[w104,w3,w4,w2,w8,w120,w103],[w147,w3,w72,w2,w8,w120,w103],[w157,w3,w72,w4,w2,w126,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_4 : qh0 1 lr_T 6 lr_d_1_6_4 := jc0 (nl_not := 2) (nl_bin := 187) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (fx0 lr_P 162 [15870453893818515935,14129468111930254837,15831766587484685751,12347539719182678997,13093575104699057243,13540340961973762747,7276327935342918493,6598606586312832063,12996234030386589454,12885601933488935413,12704519286285074698,3262500428715119098,1085021938689927981,15408420004100261565,1717015908721751477,18261277284220196223,16140151165069341168,286775924451379329,1006515413953899949,9200156886035127494,15769556748908056327,235355514722260]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_5 : LLN := [[w157,w3,w72,w4,w2,w119,w103],[w130,w3,w121,w2,w125,w9,w103],[w130,w3,w72,w2,w162,w9,w103],[w130,w3,w72,w2,w125,w134,w103],[w104,w3,w72,w4,w2,w125,w103],[w104,w3,w72,w4,w2,w134,w103],[w113,w3,w72,w4,w2,w116,w103],[w104,w3,w72,w4,w2,w116,w103],[w104,w3,w72,w4,w2,w103],[w130,w3,w72,w2,w161,w9,w103],[w130,w3,w121,w72,w2,w134],[w113,w3,w121,w4,w2,w119,w103],[w113,w0,w72,w2,w101,w103,w164],[w113,w3,w72,w4,w2,w126,w164],[w113,w3,w72,w4,w2,w174,w103],[w130,w3,w72,w2,w119,w103],[w130,w3,w72,w2,w120,w103],[w158,w3,w72,w4,w2,w119,w103],[w104,w3,w72,w4,w2,w119,w103],[w104,w3,w72,w4,w2,w120,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_5 : qh0 1 lr_T 6 lr_d_1_6_5 := jc0 (nl_not := 2) (nl_bin := 187) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (fx0 lr_P 142 [17640485519883206108,18338529830569340899,18419683982332381213,6845504966442708755,2159774770549163730,18045642361535525112,656956897042698135,17787353127012142864,1809874034984054231,16081277345867141599,6421559945126081425,2280218682354733535,9181993496603048115,8054107526661998847,9069274347089366527,6980360588368580509,17911342904316382671,508326700545513757,10374032801400156380,17780048100966338039,17778964343277988125,12925203022245502969,15208084988819896568,15807431214170602972,40797401094]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_6 : LLN := [[w147,w3,w72,w2,w120,w103],[w3,w72,w2,w165,w9,w103],[w0,w72,w110,w2,w9,w103],[w175,w72,w2,w9,w103],[w0,w72,w176,w2,w9,w103],[w150,w72,w2,w9,w103],[w3,w4,w110,w2,w8,w134,w103],[w72,w106,w43,w125,w9,w103],[w105,w72,w106,w2,w9,w103],[w72,w106,w2,w107,w9,w103],[w72,w106,w2,w43,w134,w103],[w3,w72,w4,w110,w2,w134,w103],[w4,w2,w107,w8,w134,w166],[w4,w106,w2,w107,w8,w134],[w4,w106,w43,w8,w120,w103],[w4,w43,w8,w120,w153,w103],[w4,w43,w8,w120,w103,w166],[w105,w4,w2,w8,w9,w103,w109],[w108,w72,w2,w8,w9,w103,w109],[w108,w72,w110,w2,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_6 : qh0 1 lr_T 6 lr_d_1_6_6 := jc0 (nl_not := 2) (nl_bin := 187) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (fx0 lr_P 219 [7710281073593597803,10054841079213828864,1661259535998902923,9812219272433397983,5631894955512358834,13527207571081644875,14639102513499655356,16323346100679129675,13236861855832532916,12694689656620956860,17199505685541813943,13236500907329271728,17848371912223128375,3326566992268918711,13254514923590626483,14015127051959689871,5524390204736114597,6980381904034814811,17782024282307303668,12730312736046295930,12377011837634531338,5494298115738939325,3399378376213741755,13645315310861839111,1215739964166965903,17987156981221124869,9186139239030622377,54215288756]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_7 : LLN := [[w108,w72,w2,w9,w103,w109],[w108,w4,w2,w8,w177,w9,w103],[w108,w4,w2,w8,w134,w109],[w111,w43,w125,w8,w9,w103],[w4,w43,w125,w8,w9,w103,w109],[w72,w133,w43,w8,w9,w103],[w72,w111,w2,w112,w9,w103],[w72,w4,w2,w112,w9,w103,w109],[w4,w110,w2,w107,w8,w9,w103],[w72,w111,w2,w107,w8,w9,w103],[w4,w110,w2,w43,w8,w134,w103],[w72,w111,w2,w43,w8,w134,w103],[w72,w4,w2,w43,w8,w134,w109],[w4,w110,w43,w125,w9,w103],[w72,w111,w43,w125,w9,w103],[w72,w4,w43,w125,w9,w103,w109],[w105,w72,w111,w2,w9,w103],[w105,w72,w4,w2,w9,w103,w109],[w72,w131,w2,w43,w9,w103],[w72,w133,w43,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_7 : qh0 1 lr_T 6 lr_d_1_6_7 := jc0 (nl_not := 2) (nl_bin := 187) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (fx0 lr_P 181 [12446451362227155490,11781219038125861811,1007201892752641100,17000502616855112871,17633597962770300747,16071288333581000618,68347810579153249,12811083475669125901,3615689336506023092,13815621485486623691,13824626355755260667,14623662811536927483,13810848730027483615,16999884563376290558,9006796691968688133,16937673936772000635,5124523664019258126,14958440075055006639,8875171993137937160,2571439998631901986,5561575063810865615,729007747394772474,10028373772707962354,3034283656175988493,13091835603461245730,8]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_8 : LLN := [[w72,w4,w110,w2,w107,w9,w103],[w72,w111,w2,w107,w9,w103],[w72,w4,w110,w2,w43,w134,w103],[w72,w111,w2,w43,w134,w103],[w72,w4,w2,w43,w134,w109],[w4,w178,w2,w112,w8,w9,w103],[w4,w133,w43,w8,w134,w103],[w4,w111,w2,w179,w8,w9,w103],[w4,w111,w2,w112,w8,w134,w103],[w4,w2,w112,w8,w134,w109],[w4,w2,w107,w8,w134,w109],[w4,w111,w2,w107,w8,w134],[w4,w111,w43,w8,w120,w103],[w4,w43,w8,w120,w103,w109],[w4,w43,w8,w120,w109],[w3,w72,w133,w125,w8,w9,w103],[w3,w72,w4,w2,w180,w101,w103],[w3,w121,w106,w2,w125,w9,w103],[w3,w72,w131,w2,w125,w9,w103],[w3,w131,w2,w125,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_8 : qh0 1 lr_T 6 lr_d_1_6_8 := jc0 (nl_not := 2) (nl_bin := 187) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (fx0 lr_P 179 [8133354816451608783,17496391896119042725,9358317983513042812,8205552973881781489,14015729513038154095,584898196446302117,13602213157423303756,15130224417644231931,5412285226754703606,2070234706726482351,2048112866418904860,14247956513153502378,1005117192218013924,18067239627447561319,48144017992572888,15759363793723502637,18064126185179717115,6898683117284711909,7713504462675708894,18065011142760644523,13605195991512512269,17802164792297502171,13537663111164984927,15952277565389010103,1003156260965060080,940416753178848943,13751942152415]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_9 : LLN := [[w3,w72,w133,w125,w9,w103],[w3,w72,w2,w125,w154,w9,w103],[w3,w72,w2,w154,w9,w103],[w3,w72,w106,w2,w162,w9,w103],[w3,w72,w106,w2,w125,w134,w103],[w3,w72,w106,w2,w161,w9,w103],[w3,w121,w124,w72,w2,w9,w103],[w3,w124,w72,w2,w9,w103],[w3,w121,w72,w131,w2,w9,w103],[w3,w121,w72,w2,w133,w9,w103],[w3,w72,w131,w2,w134,w103],[w3,w72,w2,w133,w134,w103],[w3,w72,w106,w2,w119,w103],[w3,w72,w106,w2,w120,w103],[w3,w4,w133,w8,w120,w103],[w3,w72,w131,w2,w154,w9,w103],[w4,w43,w8,w181,w103,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_9 : qh0 1 lr_T 6 lr_d_1_6_9 := jc0 (nl_not := 2) (nl_bin := 187) (next_not := lr_d_0_6) (next_bin := lr_d_1_5) (nx_not := lr_x_0_6) (nx_bin := lr_x_1_5) (fx0 lr_P 155 [10055171066849988082,580400163950435834,580388127117348331,2244971636031807245,2861122227806803959,3185049749282801439,3599099439836236787,16081283317128693695,2158001710116763408,2014676796025154633,14181706760325272031,2157997630924856818,17911342852132167624,1004725890853787933,2157322206633320199,14976753504745994665,7852226687958326781,1125893241316282847,15888097898571612380,13504895281514274574,7780001327785082828,2161392929666288670,18365343929590574009,13672168740755863837,844443482260896432,13623231501654560991]) lr_cfg (fun _ => lr_l_0_6) (fun _ => lr_l_1_5) lr_n_0_6 lr_n_1_5 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def lr_d_1_6 : LLN := (((lr_d_1_6_0 ++ lr_d_1_6_1) ++ (lr_d_1_6_2 ++ (lr_d_1_6_3 ++ lr_d_1_6_4))) ++ ((lr_d_1_6_5 ++ lr_d_1_6_6) ++ (lr_d_1_6_7 ++ (lr_d_1_6_8 ++ lr_d_1_6_9))))
set_option maxRecDepth 16384 in
theorem lr_l_1_6 : qh0 1 lr_T 6 lr_d_1_6 := (zh0 (zh0 (zh0 lr_l_1_6_0 lr_l_1_6_1) (zh0 lr_l_1_6_2 (zh0 lr_l_1_6_3 lr_l_1_6_4))) (zh0 (zh0 lr_l_1_6_5 lr_l_1_6_6) (zh0 lr_l_1_6_7 (zh0 lr_l_1_6_8 lr_l_1_6_9))))
def lr_x_1_6 := p9 lr_d_1_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_1_6 : 197 = lr_d_1_6.length := by decide +kernel
def lr_d_1_7_0 : LLN := [[w113,w72,w2,w41,w9,w103],[w113,w4,w2,w182,w8,w9,w103],[w113,w4,w2,w41,w8,w134,w103],[w168,w3,w72,w2,w9,w103],[w114,w0,w72,w2,w9,w103],[w114,w0,w4,w2,w8,w134,w103],[w183,w0,w72,w2,w9,w103],[w157,w0,w72,w2,w9,w103],[w113,w0,w72,w2,w125,w9,w103],[w113,w0,w121,w72,w2,w9,w103],[w113,w0,w72,w2,w134,w103],[w113,w0,w4,w2,w8,w120,w103],[w114,w18,w4,w2,w8,w134,w103],[w114,w163,w4,w2,w8,w134,w103],[w113,w105,w4,w2,w8,w9,w103],[w113,w184,w4,w2,w8,w9,w103],[w113,w108,w72,w2,w8,w9,w103],[w113,w108,w72,w2,w9,w103],[w113,w108,w4,w2,w8,w134,w103],[w113,w4,w43,w125,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_0 : qh0 1 lr_T 7 lr_d_1_7_0 := jc0 (nl_not := 0) (nl_bin := 197) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (fx0 lr_P 527 [12911296911023153954,8880039065356851127,4747423457191164716,3072658495087644476,13241785125787612196,5301033588320640613,1105649052548665193,9286191690349823076,6782652975151772198,17563934034904427823,14543652875053866326,2159619269804146594,2632402491761227798,4340479492338725966,4340479639521275003,5506886943511922191,17767940522574103226,12621492436149243744,5472410983101823105,15379594589007390851,14680271111036052665,9498106976080660642,16696218793052900536,13599946953234962896,13238247731035356343,15546061894664292286,8890402496938518463,8885055798569090110,4938112087285267256,1043493967573501876,7263853624415467183,16209515428289351926,14932859035181895611,13452505748466303487,4930105636213702886,17302763757775383420,7241682391221440451,10323496993674825724,5512344366037236805,7114205662041661334,1005914153271319364,9594149815302807536,6325241094649565407,12006361605034301476,13159353124970054964,4792468216472629829,4358160387010708660,17365177434738805564,9813880392439571592,4358167188791905828,14390060496816405308,17745283436047889347,2301613825171670128,22149189140254612,13749547868514151915,16948711414670687934,12823069424476996085]) lr_cfg (fun _ => kh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_1 : LLN := [[w114,w3,w4,w125,w8,w9,w103],[w113,w72,w4,w2,w112,w9,w103],[w113,w72,w4,w2,w107,w8,w9,w103],[w113,w72,w4,w2,w43,w8,w134,w103],[w114,w3,w72,w4,w2,w8,w134,w103],[w113,w72,w4,w43,w125,w9,w103],[w114,w3,w72,w4,w125,w9,w103],[w113,w105,w72,w4,w2,w9,w103],[w113,w72,w4,w2,w43,w9,w103,w164],[w114,w3,w72,w4,w2,w9,w103,w164],[w113,w72,w4,w2,w107,w9,w103],[w113,w72,w4,w2,w43,w134,w103],[w114,w3,w72,w4,w2,w134,w103],[w113,w170,w4,w2,w43,w8,w134,w103],[w114,w3,w170,w4,w2,w8,w134,w103],[w113,w4,w2,w179,w8,w9,w103],[w113,w4,w2,w112,w8,w9,w103,w185],[w113,w4,w2,w112,w8,w134,w103],[w113,w4,w2,w107,w8,w134,w103],[w113,w4,w2,w107,w8,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_1 : qh0 1 lr_T 7 lr_d_1_7_1 := jc0 (nl_not := 0) (nl_bin := 197) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (fx0 lr_P 429 [4728514286782951428,1006488827864391659,6296582798101951728,6171354200975711272,15063965169224027167,1005762067271375682,15717357648985775913,2246458824537883981,3396557509198377211,7115617715453108037,5405216217296226660,4530251809830125232,12804912328475686128,3885457743548432052,16937668783889301039,1869451153102540464,5692795653807799988,6072927196047690523,6145813561781200984,2684978070465004867,17442990073768337234,4840420355737272211,5529768504503173042,2972272350012090532,13509757355549672002,6978601815752635471,432116388983752987,11507895471735268084,17604391157240953627,1975278200191730900,6987726878196633520,5725751433953493428,10810116828305535409,17962231105322960313,6076571704926642133,1144211116947653662,5120423646461183597,14155936298588063023,14251001398641968567,4955565217555853227,4925631550666945974,6645893330459646844,13572770637831061452,2255277898811095900,14725588036549924095,12848607404131858735,661953814663500533]) lr_cfg (fun _ => kh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_2 : LLN := [[w113,w4,w2,w43,w141,w8,w134,w103],[w114,w3,w4,w2,w141,w8,w134,w103],[w113,w4,w43,w8,w120,w103],[w114,w3,w4,w8,w120,w103],[w114,w105,w4,w2,w8,w9,w103],[w114,w184,w4,w2,w8,w9,w103],[w114,w108,w72,w2,w8,w9,w103],[w114,w108,w72,w2,w9,w103],[w114,w108,w4,w2,w141,w8,w9,w103],[w114,w108,w4,w2,w8,w134,w103],[w114,w4,w43,w125,w8,w9,w103],[w114,w4,w2,w43,w8,w9,w103,w164],[w130,w72,w2,w43,w8,w9,w103],[w114,w72,w4,w2,w112,w9,w103],[w114,w72,w4,w2,w107,w8,w9,w103],[w114,w72,w4,w2,w43,w8,w134,w103],[w114,w72,w4,w43,w125,w9,w103],[w114,w105,w72,w4,w2,w9,w103],[w114,w72,w4,w2,w43,w9,w103,w164],[w130,w72,w2,w43,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_2 : qh0 1 lr_T 7 lr_d_1_7_2 := jc0 (nl_not := 0) (nl_bin := 197) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (fx0 lr_P 471 [13961259199715304966,7052543608195343457,12734822309101060285,2282194673138920182,12354212389017811897,5733006957386315327,3439383377249918395,13475911429366415047,844056573822876336,9181515538292759901,1006193652297059260,8285133747543915504,13938619350312116139,5402160658093486270,6161563641160414548,6001725952251022143,2619804116198784068,2614072370205815991,14390329497248023592,4600442363998155715,16732138711097549952,17849933895819623665,14389387267321658323,16085825374999000003,10700435931329221745,4950569540426288236,14217586898440051580,12676483988499220724,17306539430461172495,4271787305621844020,1005507023027320299,18320444389497261872,18424872790608448225,3252197887960596433,13627764404827976237,6277069864111841512,5962534207244844840,1215769749360243957,12620199238616069165,4701654606823795957,497399212540059461,8019573809939078957,12692819560157348857,2161374534444119230,2157282427962044440,13741803752468165928,17601015941845799934,9602640993367044109,4936472220579721861,12030614715580629845,6890698880901403173,17779982305196203809,8932013451215250124,5696643559331510448,10071448109594872747]) lr_cfg (fun _ => kh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_3 : LLN := [[w114,w72,w4,w2,w107,w9,w103],[w114,w72,w4,w2,w43,w134,w103],[w114,w184,w170,w4,w2,w8,w9,w103],[w114,w170,w4,w2,w112,w8,w9,w103],[w114,w170,w4,w2,w107,w8,w9,w103],[w114,w170,w4,w2,w43,w8,w134,w103],[w130,w4,w2,w43,w8,w134,w103],[w114,w4,w2,w179,w8,w9,w103],[w114,w4,w2,w112,w8,w9,w103,w185],[w114,w4,w2,w112,w8,w134,w103],[w114,w184,w4,w2,w107,w8,w9,w103],[w114,w4,w2,w179,w107,w8,w9,w103],[w114,w4,w2,w107,w141,w8,w9,w103],[w114,w4,w2,w107,w8,w134,w103],[w114,w4,w2,w107,w8,w134],[w114,w4,w2,w43,w141,w8,w134,w103],[w114,w4,w43,w8,w120,w103],[w113,w4,w2,w186,w8,w9,w103],[w113,w4,w2,w171,w8,w134,w103],[w113,w18,w4,w2,w8,w120,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_3 : qh0 1 lr_T 7 lr_d_1_7_3 := jc0 (nl_not := 0) (nl_bin := 197) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (fx0 lr_P 349 [1215840086617719263,18023200323309030577,14180651276511224373,685073853977983927,6633714916065605980,5112892842430701050,1967223412356828187,11958252577030369275,6576427828965924772,2098496028215585184,3283134952172949392,5700590227223804205,14338213126132801436,5892191862987365452,17496983420371096660,7241779533518463245,16076932375419142868,10329274180640698513,17607803805537205957,17420422258058308184,16115485050536657421,16117193144499810576,6576598733814083985,13241785451234688782,18213280231284577013,13948175037476311309,14246236675473001413,13602220751915525620,17781829104452172997,18138190100103650262,6576871184474572434,15407020179224965307,6727546331975192498,13136907037306032607,18065960844775739211,5732884093027068676,13535277856507919547,17343571954827555572,16520686796053752077,3255333003004986433,15059686550907689318,18177754585256347775,17035784844190948971,17205640312429234303,0]) lr_cfg (fun _ => kh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_4 : LLN := [[w113,w4,w2,w173,w8,w134,w103],[w113,w163,w4,w2,w8,w120,w103],[w157,w3,w4,w2,w8,w9,w103,w164],[w157,w3,w72,w4,w2,w8,w134,w103],[w130,w3,w72,w2,w125,w8,w9,w103],[w113,w3,w4,w2,w162,w8,w9,w103],[w160,w3,w4,w2,w125,w8,w9,w103],[w113,w3,w4,w2,w125,w141,w9,w103],[w113,w3,w4,w2,w125,w8,w134,w103],[w113,w3,w4,w2,w161,w8,w9,w103],[w113,w3,w121,w4,w2,w8,w9,w187],[w113,w3,w121,w4,w2,w8,w134,w103],[w113,w3,w72,w4,w2,w141,w9,w187],[w113,w3,w72,w4,w2,w188,w9,w103],[w113,w3,w72,w4,w2,w141,w134,w103],[w113,w3,w72,w4,w2,w8,w119,w103],[w113,w3,w4,w2,w8,w119,w103],[w113,w3,w72,w4,w2,w8,w120,w103],[w157,w3,w72,w4,w2,w101,w103],[w157,w3,w72,w4,w2,w9,w103,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_4 : qh0 1 lr_T 7 lr_d_1_7_4 := jc0 (nl_not := 0) (nl_bin := 197) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (fx0 lr_P 211 [6583023820861620710,4928082443036916575,5036911578016668540,7745140688575379124,17358480172252945166,3169415297382943323,13792588296592292198,5983235181946208202,17787572528086241460,5094123134652329938,6920701441616080667,10439111028948813355,2188857470767461132,6980539851980798308,350372634273053708,15914610305734131932,15874560712027221828,14120667246279642991,5094186647175298048,5405644122130181899,2368620252113458975,15328519977867902211,18004653399782324697,205759739636231]) lr_cfg (fun _ => kh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_5 : LLN := [[w157,w3,w72,w4,w2,w134,w103],[w113,w3,w121,w4,w2,w125,w9,w103],[w130,w3,w72,w2,w125,w9,w103],[w113,w3,w72,w4,w2,w162,w9,w103],[w160,w3,w72,w4,w2,w125,w9,w103],[w113,w3,w72,w4,w2,w125,w134,w103],[w113,w3,w72,w4,w2,w161,w9,w103],[w130,w3,w121,w72,w2,w9,w103],[w113,w3,w121,w72,w4,w2,w54,w103],[w113,w3,w121,w72,w4,w2,w9,w187],[w113,w3,w121,w72,w4,w2,w134,w103],[w113,w3,w72,w4,w2,w101,w103,w164],[w113,w3,w72,w4,w2,w54,w103,w164],[w130,w3,w72,w2,w134,w103],[w113,w3,w72,w4,w2,w119,w103],[w113,w3,w72,w4,w2,w120,w103],[w113,w3,w170,w4,w2,w8,w120,w103],[w130,w3,w4,w2,w8,w120,w103],[w113,w3,w189,w4,w2,w8,w9,w103],[w113,w3,w4,w2,w141,w8,w120,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_5 : qh0 1 lr_T 7 lr_d_1_7_5 := jc0 (nl_not := 0) (nl_bin := 197) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (fx0 lr_P 319 [842397458171846748,17968255276702415452,13236230066730015143,15749615220617567956,14492019356950460606,17923957613481791967,1727330640682754965,16797847784521678475,13924286839369595696,2160935544311247864,17416667910376915193,4993220057969581863,2157683676378045243,14168851343388098346,17626961075825048562,14059982918692052795,3184593331387698674,13958823839163810687,1005081595042203570,11501357625281289177,4106662252609489370,13400659281771887056,17981565021947140457,11094914509626239517,10343394625885616528,11781184396161137649,13896994145646841739,13896997670492175821,7130407741047983565,2878061612106630364,13304160426679250971,7730066679253807105,14151983192566931307,13164498565975459511,4559532541584978358,17775739748324783798,12753345781459705600,17298232739162471670,2264124234410978246,5980797815462232317,5093623697259888820,2907]) lr_cfg (fun _ => kh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_6 : LLN := [[w147,w3,w4,w2,w8,w120,w103],[w3,w4,w2,w165,w8,w9,w103],[w175,w4,w2,w8,w9,w103],[w3,w4,w2,w8,w134,w190],[w3,w4,w110,w2,w8,w9,w103],[w72,w106,w2,w43,w9,w103],[w3,w72,w4,w110,w2,w9,w103],[w4,w106,w2,w107,w8,w9,w103],[w4,w2,w107,w8,w9,w103,w166],[w4,w106,w2,w43,w8,w134,w103],[w4,w191,w43,w8,w134,w103],[w4,w2,w43,w8,w134,w103,w166],[w3,w4,w2,w8,w134,w109],[w108,w4,w2,w8,w9,w103,w109],[w4,w110,w2,w43,w8,w9,w103],[w72,w111,w2,w43,w8,w9,w103],[w72,w4,w2,w43,w8,w9,w103,w109],[w72,w4,w110,w2,w43,w9,w103],[w72,w111,w2,w43,w9,w103],[w72,w4,w2,w43,w9,w103,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_6 : qh0 1 lr_T 7 lr_d_1_7_6 := jc0 (nl_not := 0) (nl_bin := 197) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (fx0 lr_P 466 [18188631548819009643,13726691265944251388,2292884962683713206,135672016007004413,1877435000856629776,17237224411167754,12889894743640799019,14297992832657247084,14909654949727792233,14680270677966827980,6489115695035621830,11546402337093354096,17927700594868341707,2461862942307825883,12451528416684810280,6277974981227509896,11592125047331746440,4396360034347695285,12626138364127464352,16103177194443062829,7642031507177973104,10333960329359006890,1107991254729254413,7183141104581998272,7953428074805684630,11065879045403860155,365037843086954336,11469830836090223718,6483993541102662325,6641500987605343453,11509892171590639564,17802161643128725413,3034419800865293775,12091897758615774383,760257779866209778,3242732826561380903,17703515770557838576,2471197187179760428,17634068414968550016,16115206711679973403,759434831734832753,17806655477597211898,9244628930017408176,374725666449924744,2159337344541406448,9497952533953072024,180745025852219211,9838901510107017954,16100919315867927007,11576679723003933313,3507374068955150370,17339061004276572298,52]) lr_cfg (fun _ => kh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_7 : LLN := [[w4,w178,w2,w43,w8,w9,w103],[w4,w133,w43,w8,w9,w103],[w4,w111,w2,w112,w8,w9,w103],[w4,w2,w112,w8,w9,w103,w109],[w4,w111,w2,w107,w8,w9,w103],[w4,w2,w107,w8,w9,w103,w109],[w4,w111,w2,w43,w141,w8,w9,w103],[w4,w2,w43,w8,w177,w9,w103],[w4,w111,w2,w43,w8,w134,w103],[w4,w2,w43,w8,w134,w103,w109],[w4,w2,w43,w8,w134,w109],[w192,w4,w2,w8,w9,w103],[w3,w176,w4,w2,w8,w9,w103],[w3,w72,w176,w4,w2,w9,w103],[w3,w72,w2,w133,w8,w9,w103],[w3,w72,w106,w2,w125,w9,w103],[w3,w121,w72,w106,w2,w9,w103],[w3,w72,w131,w2,w9,w103],[w3,w72,w2,w133,w9,w103],[w3,w72,w106,w2,w134,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_7 : qh0 1 lr_T 7 lr_d_1_7_7 := jc0 (nl_not := 0) (nl_bin := 197) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (fx0 lr_P 475 [3814598365140886128,3074975443210788720,2293161117157998398,975874778538647085,17643445874799291019,2457827066507941917,5827563419731153453,2503802379097332984,3246563587779402780,2432104186220653852,16083447768516579102,2160134688882009456,13964156804492601897,15920260191960031142,1005149074647970271,3814598370006473914,10723043353591094384,70097176885791072,18036063415236157292,7808389652928932125,18067347006644589023,14712426675755030813,16138400731178683468,2075117798986926977,10511239201984405435,14678850293240474821,11657228649012071365,11343557862709119779,14658286815844442999,7809741398893801373,8082699882597124651,1005380998440979632,5416612903291858994,13597133338056870664,16086095961910706340,13802163676844852000,2273099512436171568,18229459689396037821,554455959149785227,17114658509784083323,10511128911361924939,13599954787882823384,16797851389937585659,8865256940884270586,17632912650344803403,7706983567152074097,16366699807896448044,2157455334720873249,17442244685867376537,18059961228401064477,11664077795781237021,3174229548213513203,12836142178067411471,17922270645781260536,16770720974588590365,10028441645525638640,16612488327445089566,2160816217969288705,3204907058111429625,9952389137912524394,2764]) lr_cfg (fun _ => kh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_8 : LLN := [[w3,w4,w2,w133,w8,w134,w103],[w3,w4,w106,w2,w8,w120,w103],[w3,w4,w2,w8,w120,w153,w103],[w3,w4,w2,w8,w120,w103,w166],[w4,w2,w43,w8,w193,w103,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_8 : qh0 1 lr_T 7 lr_d_1_7_8 := jc0 (nl_not := 0) (nl_bin := 197) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (fx0 lr_P 119 [15641160305862443257,1004320111410683377,17298062013907460074,7712052286734454716,4548191241060224939,30235472056425980,13164268067628691708,7728294912158823158,3457646514287325198,1039201172198419207,6700454918370748080,18428945139489244623,7712045325226080013,11664161381144641706,13487447479026491563,3018]) lr_cfg (fun _ => kh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def lr_d_1_7 : LLN := (((lr_d_1_7_0 ++ lr_d_1_7_1) ++ (lr_d_1_7_2 ++ lr_d_1_7_3)) ++ ((lr_d_1_7_4 ++ lr_d_1_7_5) ++ (lr_d_1_7_6 ++ (lr_d_1_7_7 ++ lr_d_1_7_8))))
set_option maxRecDepth 16384 in
theorem lr_l_1_7 : qh0 1 lr_T 7 lr_d_1_7 := (zh0 (zh0 (zh0 lr_l_1_7_0 lr_l_1_7_1) (zh0 lr_l_1_7_2 lr_l_1_7_3)) (zh0 (zh0 lr_l_1_7_4 lr_l_1_7_5) (zh0 lr_l_1_7_6 (zh0 lr_l_1_7_7 lr_l_1_7_8))))
def lr_x_1_7 := p9 lr_d_1_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_1_7 : 165 = lr_d_1_7.length := by decide +kernel
def lr_d_1_8_0 : LLN := [[w113,w4,w2,w41,w8,w9,w103],[w168,w3,w4,w2,w8,w9,w103],[w114,w0,w4,w2,w8,w9,w103],[w183,w0,w4,w2,w8,w9,w103],[w113,w0,w72,w2,w9,w103],[w113,w0,w4,w2,w8,w134,w103],[w194,w3,w4,w2,w141,w8,w9,w103],[w194,w3,w4,w2,w8,w134,w103],[w114,w18,w4,w2,w8,w9,w103],[w114,w163,w4,w2,w8,w9,w103],[w113,w108,w4,w2,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8_0 : qh0 1 lr_T 8 lr_d_1_8_0 := jc0 (nl_not := 0) (nl_bin := 165) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (fx0 lr_P 517 [16078781011774878690,16356401092637108496,4556662005976949698,2958627195494505512,14127607373079800260,3075712397162324515,15200279025101765664,3030812796384149024,17685485063261466398,13217890936383220642,4500019579517552546,2864925165037437483,4336445339689952291,7406239116355158982,2157918271330240156,5472972405904406294,1124824735300132387,13416037458358513198,3758864583625174188,2540649456344466232,14974189432509506557,17565097110677425651,4355262104932723469,5063847260221007430,7426270212739459014,18378973535483093481,7215011814305049672,131928957230190064,2368642731736890443,5448312607766526404,12907206903237751986,7065572911950722226,17944984282583832875,10865226558182132070,11043404586931108240,16817542072433556630,13523401962954648769,3782869171185345206,12994049710731295863,15791101565440646589,18324968478113676723,5907894911393658356,3535571394500001359,3823332007194309607,3617009678232597555,1138092366046653618,8799771948497004229,2539594195483960436,17472880391934124580,3325943242677174929,4556662005977071420,17784012200868038344,15537]) lr_cfg (fun _ => kh0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_d_1_8_1 : LLN := [[w113,w72,w4,w2,w43,w8,w9,w103],[w114,w3,w72,w4,w2,w8,w9,w103],[w113,w72,w4,w2,w43,w9,w103],[w114,w3,w72,w4,w2,w9,w103],[w113,w170,w4,w2,w43,w8,w9,w103],[w114,w3,w170,w4,w2,w8,w9,w103],[w113,w4,w2,w112,w8,w9,w103],[w113,w4,w2,w107,w8,w9,w103],[w113,w4,w2,w43,w141,w8,w9,w103],[w114,w3,w4,w2,w141,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8_1 : qh0 1 lr_T 8 lr_d_1_8_1 := jc0 (nl_not := 0) (nl_bin := 165) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (fx0 lr_P 568 [3726739422628249607,238412409959614468,4908788774604159411,4313686528893909831,4264082975832678274,14142670562240510939,9438899121096495863,9450816665550849796,12699323909438179387,12987055050244699522,11187922532121697165,12731871583513033547,12948537283060153812,586309854230983613,9489150093283559480,9260332672130200379,18106971857477678003,9403766432221305627,3331293877716158495,10664440906088171592,9802307755607079707,13260916724967422770,12949122228259423106,13007389443051174723,6866611863849989043,3331293877715919799,145014590495408123,11182496080912728882,15801802096940392333,7707946905000610811,17584858642432101773,225745929746449476,2604284769600786684,13022397690594738980,15469726241449361341,9173682479886039256,6467704722344301684,1142773002419838802,5715892238113283885,6327081688383223038,6904284231989786159,5138879289990046966,11469750980359077703,2792801252361277936,5835736377451028639,5833586258239692747,17612534366261670047,12744916440355470497,13880646278384633546,5417838068118670089,13004691206833188099,5462248267001318180,718258503604986613,17303075586749546420,13019914651804107989,13014307825910546900,8954523046158523204,14833675864539182236,11677258930371427277,1855]) lr_cfg (fun _ => kh0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_d_1_8_2 : LLN := [[w113,w4,w2,w43,w8,w134,w103],[w114,w3,w4,w2,w8,w134,w103],[w114,w108,w4,w2,w8,w9,w103],[w114,w72,w4,w2,w43,w8,w9,w103],[w114,w72,w4,w2,w43,w9,w103],[w114,w170,w4,w2,w43,w8,w9,w103],[w130,w4,w2,w43,w8,w9,w103],[w114,w4,w2,w112,w8,w9,w103],[w114,w4,w2,w107,w8,w9,w103],[w114,w4,w2,w43,w141,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8_2 : qh0 1 lr_T 8 lr_d_1_8_2 := jc0 (nl_not := 0) (nl_bin := 165) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (fx0 lr_P 546 [10307438481396921865,10331533717496938685,2255189659237090767,4970280093235737755,13884797212425380025,14683922559884748283,15417786651446825979,13886299252897890486,418711323954628101,13011197714970164412,18106249469078749360,795806454918923716,836912653143372335,17796830494977920814,8306879786582832755,2603132408301858622,12966675050633788452,17565103145593219183,16069955930476723331,5440356307699158400,9456308725536874975,18154068304085244672,8359516886726822811,4275310985997303732,4264082975832620930,14142670098384042971,9583014309172376823,4255042414026881032,2087427450878833592,13813822360474565435,17881557967375217073,9431577904212035718,12853268148798389380,15002372200644870257,17480432617697529602,4765019227259434006,10734568128416714226,2098441440625392708,2315453229913940482,5707452847622378016,3183874460206575395,13308375161418624798,11657766457582334168,5185768490450239309,17430950873811681103,13285578502330197498,3376377775042777341,16497916129471096053,1089549242557789564,1006445628530599165,861567467266576145,4572547946133123787,17658416994131799074,13046824752257157968,1008594342531518716,11670735155299271851,18180869434700067935,8776623633717665603,3814598374205377280,14815518020176441792,12990619885037800923,1004513497892504653,712698290066]) lr_cfg (fun _ => kh0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_d_1_8_3 : LLN := [[w114,w4,w2,w43,w8,w134,w103],[w113,w4,w2,w171,w8,w9,w103],[w183,w18,w4,w2,w8,w9,w103],[w113,w18,w4,w2,w8,w134,w103],[w113,w4,w2,w173,w8,w9,w103],[w183,w163,w4,w2,w8,w9,w103],[w113,w163,w4,w2,w8,w134,w103],[w183,w3,w72,w4,w2,w8,w9,w103],[w183,w3,w72,w4,w2,w9,w103],[w183,w3,w4,w2,w8,w134,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8_3 : qh0 1 lr_T 8 lr_d_1_8_3 := jc0 (nl_not := 0) (nl_bin := 165) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (fx0 lr_P 487 [10307538929124163676,17941128133411079629,12732467438395572316,14006059551209813184,10317196219913654196,5028919602970314495,4595074372473308411,3859485879780984260,13669221857245410611,4446235164589044445,17715773410492146651,5761499903639375844,17689265174451289535,17316288829756595638,8604117688420956132,9165708369853540348,13135631371977506358,7257070436601756124,8054378954781154668,7384887853792388206,16135383846523148614,7940380698656308400,18209965680070898740,1215914325249953697,2254666543774060788,11270755394497083338,2158200183930725110,5472972405904472039,2536157943946224435,14673565262281384739,16593128782984668874,5063847350414753823,13093761721261725638,589520432506042357,227448762934198279,4412825033949317323,3713389590312662207,6265831704157703160,2819498706619707615,9419924705257442123,3641169129684600840,13800106610016434184,13785111705183336500,12745001079619762228,12451534584169014461,14524210003902606267,14681671038357457925,7578263274427446987,13024240550299483228,11140698399762597314,7762741650325747404,1564]) lr_cfg (fun _ => kh0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_d_1_8_4 : LLN := [[w157,w3,w72,w4,w2,w8,w9,w103],[w113,w3,w72,w4,w2,w125,w8,w9,w103],[w113,w3,w4,w2,w125,w8,w9,w103],[w113,w3,w121,w4,w2,w8,w9,w103],[w113,w3,w72,w4,w2,w8,w9,w103,w164],[w130,w3,w72,w2,w8,w9,w103],[w113,w3,w72,w4,w2,w8,w9,w103,w187],[w113,w3,w72,w4,w2,w141,w9,w103],[w113,w3,w72,w4,w2,w8,w134,w103],[w157,w3,w72,w4,w2,w9,w103],[w113,w3,w72,w4,w2,w125,w9,w103],[w113,w3,w121,w72,w4,w2,w9,w103],[w113,w3,w72,w4,w2,w9,w103,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8_4 : qh0 1 lr_T 8 lr_d_1_8_4 := jc0 (nl_not := 0) (nl_bin := 165) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (fx0 lr_P 613 [9225847051085101064,2914770325609708796,5425653700023912604,16078649966325718941,5448312987872601888,3463181114272481180,4991479303653056448,13749519400954436411,1134976182063968259,7058194722646315069,4273590334396855123,12962404336083376908,6858005800404761289,17305929614564497403,5131063082978623733,17723850660434474484,6848580077992147380,5480304331287360703,14852607068494233199,5629266773278784514,17348511335624793923,3632168480275575424,3688395057106354655,2464424412488694771,1120104374602507043,2097704956048044498,10333775189284719499,7562319762500925622,3184322025338473245,14176890771172672196,337911743634177826,3797379502445468747,4943998338050294736,6866238752680006475,12830179970370970811,645055719198211935,7808991047894679775,14267515797177263616,4928737080693362639,812473415470835759,8001480433583442303,17733936672841044687,9477834790741146409,9500353084065523840,16771671680463940480,5447378441398958132,14685336560830652543,18365346046954602427,17091169635371001885,141791732618509571,4920241086854327108,9159020979739225468,12952019254705894321,9484347825897717683,14928107873357837056,5203120677016526595,14144473967367599188,1966941811288372727,6895589324112363291,16280574176731525839,11546400546001445360,16284487723010109448,17531985018164823084,12830179991526605793,13447517723579969055,7741604726227651]) lr_cfg (fun _ => kh0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_d_1_8_5 : LLN := [[w130,w3,w72,w2,w9,w103],[w113,w3,w72,w4,w2,w9,w103,w187],[w113,w3,w72,w4,w2,w134,w103],[w113,w3,w4,w2,w195,w8,w9,w103],[w113,w3,w121,w170,w4,w2,w8,w9,w103],[w113,w3,w170,w4,w2,w8,w9,w187],[w113,w3,w170,w4,w2,w141,w8,w9,w103],[w113,w3,w170,w4,w2,w8,w134,w103],[w130,w3,w4,w2,w8,w134,w103],[w113,w3,w196,w4,w2,w8,w9,w103],[w113,w3,w4,w2,w141,w8,w9,w187],[w113,w3,w4,w2,w197,w8,w9,w103],[w113,w3,w4,w2,w8,w188,w9,w103],[w113,w3,w4,w2,w141,w8,w134,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8_5 : qh0 1 lr_T 8 lr_d_1_8_5 := jc0 (nl_not := 0) (nl_bin := 165) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (fx0 lr_P 561 [14930075008217592370,14047345371541353260,1120104361717605155,14461638445449914610,12443494186442778866,4192860737393373228,8954198682971714604,13015151429196461100,12838674788892521156,14966248953261133299,17971061903071084786,10811337374758345704,10672204491553917334,17416714329986677055,12881279795917224761,14553399767341185425,262053722213854235,3114472525380440316,4807526943993840755,1006786211829588191,196383821968198610,1004882500432112387,274996692059726002,8954525557923201722,17489973722039055403,7135393652514193933,10858092999557297204,10417103053844289024,5279613258705573529,14336913304538683332,7578371759806517434,10917252783737534729,16112768932604004752,15558023501817944768,2017887313180866801,18014672011322585103,11745522093626538253,12943412466927077891,14145200410804373298,841060749049283255,12694395465152125362,2018686838771862786,5609167662716110045,18220670261864693359,15000098218688074253,13852245347053797500,4923638586465865169,1066679433797361020,998427887143750572,14051371303446548703,15297761322192850993,17590352352273314908,1007924649388523272,2133312092770094050,436779234808455264,4928136351938003430,1007785554995471996,841290819315764185,12235813555702]) lr_cfg (fun _ => kh0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_d_1_8_6 : LLN := [[w113,w3,w4,w2,w8,w120,w103],[w3,w4,w2,w8,w9,w103,w190],[w4,w106,w2,w43,w8,w9,w103],[w4,w191,w43,w8,w9,w103],[w4,w2,w43,w8,w9,w103,w166],[w3,w4,w2,w8,w9,w103,w109],[w4,w111,w2,w43,w8,w9,w103],[w4,w2,w43,w8,w9,w103,w109],[w3,w72,w106,w2,w9,w103],[w3,w4,w2,w133,w8,w9,w103],[w3,w4,w106,w2,w8,w134,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8_6 : qh0 1 lr_T 8 lr_d_1_8_6 := jc0 (nl_not := 0) (nl_bin := 165) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (fx0 lr_P 569 [3108903989981291,7713768714055453451,17777061687821173215,9154512970472254448,8992640298295686837,17482707720171126635,822972318886095817,1012162622998916926,8288724695414662967,12835314064500666928,12878829426826850764,11537274212205115916,12712713621879942396,13806948432547666434,15132132141864861227,14658286738285207586,13771578609048278815,8213914042415598972,5310360446085330723,8120191833515012912,3512120563600502967,12835314129177899890,14680624246823045996,8636762687477592122,17781006290290895920,16657534430707989227,516514790669974994,2351620540763124427,13897978767767358642,8133233452588707003,11537274228480896057,12712714721391570172,12619780115805755906,153165414378114302,14637264165329317152,10157777360080849677,11655159657061478887,8336007653401931597,2452819293010460607,13550760223660776651,12642625375852952267,7785580776623382143,7795062574882005215,9358206016106975084,13799926632409266699,1005008465049106491,2536145356746214867,1005090765369291555,16072540243917443027,2464087137262449777,3660566137243111939,13308375161418624818,13893605892787056856,627077667076702463,17442207287717457933,15777910507182979101,7055291853480498662,6946345508445101664,17906839660901961502,1993216]) lr_cfg (fun _ => kh0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_d_1_8_7 : LLN := [[w3,w4,w2,w191,w8,w134,w103],[w3,w4,w2,w8,w134,w103,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8_7 : qh0 1 lr_T 8 lr_d_1_8_7 := jc0 (nl_not := 0) (nl_bin := 165) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (fx0 lr_P 79 [13659148704803407462,5072878800902448128,801243356419459851,10259312515528132174,3357036157744344767,17640560217966110214,1136602441469775708]) lr_cfg (fun _ => kh0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_d_1_8 : LLN := (((lr_d_1_8_0 ++ lr_d_1_8_1) ++ (lr_d_1_8_2 ++ lr_d_1_8_3)) ++ ((lr_d_1_8_4 ++ lr_d_1_8_5) ++ (lr_d_1_8_6 ++ lr_d_1_8_7)))
theorem lr_l_1_8 : qh0 1 lr_T 8 lr_d_1_8 := (zh0 (zh0 (zh0 lr_l_1_8_0 lr_l_1_8_1) (zh0 lr_l_1_8_2 lr_l_1_8_3)) (zh0 (zh0 lr_l_1_8_4 lr_l_1_8_5) (zh0 lr_l_1_8_6 lr_l_1_8_7)))
def lr_x_1_8 := p9 lr_d_1_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_1_8 : 81 = lr_d_1_8.length := by decide +kernel
def lr_d_1_9_0 : LLN := [[w113,w0,w4,w2,w8,w9,w103],[w194,w3,w4,w2,w8,w9,w103],[w113,w4,w2,w43,w8,w9,w103],[w114,w3,w4,w2,w8,w9,w103],[w114,w4,w2,w43,w8,w9,w103],[w113,w18,w4,w2,w8,w9,w103],[w113,w163,w4,w2,w8,w9,w103],[w183,w3,w4,w2,w8,w9,w103],[w113,w3,w72,w4,w2,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_9_0 : qh0 1 lr_T 9 lr_d_1_9_0 := jc0 (nl_not := 0) (nl_bin := 81) (next_not := []) (next_bin := lr_d_1_8) (nx_not := []) (nx_bin := lr_x_1_8) (fx0 lr_P 548 [3978709489919947586,4017847769187034163,3617060076569900067,11741641652546470898,4255328374585415743,2368735586145923343,18229576265381644084,2368746410627815175,2536150227634808628,12830559400306090787,1111435698047992508,13230179030427268316,50338970996520441,8771240071282249483,12735530072018286351,13004178511029768688,795808588847909696,331872131295852063,863688896622049031,8363039713681199280,5116642899366885812,13381445872303256587,13974863972547908089,854367748027115954,11203183732623192367,3814742446436283231,5152953171368605447,2607314854820901423,13885735954736959131,15782285110922403703,8302381793122270987,4819823018748873779,3761411425577464643,17649818878635421891,16077301867196592029,3977649630146264240,3401400991675020147,5834100489896342326,11303279675240698102,8619157406688963014,18190169184668971120,1113317058147088135,1510041912597229178,3109386327318015159,13150470290066230450,15417732208769024700,11255375635960330283,18161904593578176571,5153212023166404860,14920289480657875748,8972353810345430064,5414722580420184115,17631786878776581036,17348080322907041538,881311561802805773,9724326855520762636,868073161273904908,466876431]) lr_cfg (fun _ => kh0 0 lr_T 9) (fun _ => lr_l_1_8) rfl lr_n_1_8 rfl rfl (by decide +kernel)
def lr_d_1_9_1 : LLN := [[w113,w3,w72,w4,w2,w9,w103],[w113,w3,w170,w4,w2,w8,w9,w103],[w130,w3,w4,w2,w8,w9,w103],[w113,w3,w4,w2,w8,w9,w103,w187],[w113,w3,w4,w2,w141,w8,w9,w103],[w113,w3,w4,w2,w8,w134,w103],[w3,w4,w106,w2,w8,w9,w103],[w3,w4,w2,w191,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_9_1 : qh0 1 lr_T 9 lr_d_1_9_1 := jc0 (nl_not := 0) (nl_bin := 81) (next_not := []) (next_bin := lr_d_1_8) (nx_not := []) (nx_bin := lr_x_1_8) (fx0 lr_P 577 [3475449547776865032,3623179093938385027,9525429339656052979,1981853556688827260,3684991639975084255,4322345074121974555,3460771888916133967,3441596958344610334,2532227109947063600,8945332085751489588,1440658387331007027,3146904593150160943,9371412632356201227,17442315170901186223,940685176714632461,2733914630733951503,8011940922684224043,15263596543996014635,3620382978394107699,2533080949717086770,5552125858046530291,3106724121861476879,12876566264018301455,53975853857217289,35099377920589067,5311094011366388524,810846720608738203,12960571123457404028,3135904398792410236,10732837452011735819,2368665865016685100,6907726499190714556,15762793025093288649,340520970289724109,880949929025255878,14268727251200622784,5431891681199496297,5062293114778761667,13789966279090011211,17347935086198063860,13024233255521430797,18099910887643279833,18069772594542628109,1005746234172640178,6961210373828566962,14971661462840324175,1109397752303627274,7876636455387313297,13023396331776658116,2736722675987464080,14830550865150763193,8300177488772070090,14065365280351271759,230563405888636665,6976955654665927712,11270753607165627661,5310996531246997750,5130515435874793371,4159554137802978315,238298473828134448,806992318941937603,12949069929483]) lr_cfg (fun _ => kh0 0 lr_T 9) (fun _ => lr_l_1_8) rfl lr_n_1_8 rfl rfl (by decide +kernel)
def lr_d_1_9_2 : LLN := [[w3,w4,w2,w8,w9,w103,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_9_2 : qh0 1 lr_T 9 lr_d_1_9_2 := jc0 (nl_not := 0) (nl_bin := 81) (next_not := []) (next_bin := lr_d_1_8) (nx_not := []) (nx_bin := lr_x_1_8) (fx0 lr_P 50 [8302165131437487923,13897943262142804023,3151409207450406395,18429577852968776451,15205001139443818402,3]) lr_cfg (fun _ => kh0 0 lr_T 9) (fun _ => lr_l_1_8) rfl lr_n_1_8 rfl rfl (by decide +kernel)
def lr_d_1_9 : LLN := (lr_d_1_9_0 ++ (lr_d_1_9_1 ++ lr_d_1_9_2))
theorem lr_l_1_9 : qh0 1 lr_T 9 lr_d_1_9 := (zh0 lr_l_1_9_0 (zh0 lr_l_1_9_1 lr_l_1_9_2))
def lr_x_1_9 := p9 lr_d_1_9
theorem lr_n_1_9 : 18 = lr_d_1_9.length := rfl
def lr_d_1_10 : LLN := [[w113,w3,w4,w2,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_10 : qh0 1 lr_T 10 lr_d_1_10 := jc0 (nl_not := 0) (nl_bin := 18) (next_not := []) (next_bin := lr_d_1_9) (nx_not := []) (nx_bin := lr_x_1_9) (fx0 lr_P 63 [13869995246023209735,9363836008993050560,1221391354785202131,5179407285567013900,17346388854747296667,6705280100550161264,12397303600135872411,46111]) lr_cfg (fun _ => kh0 0 lr_T 10) (fun _ => lr_l_1_9) rfl lr_n_1_9 rfl rfl (by decide +kernel)
def lr_d_2_3 : LLN := [[w121,w43,w116,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_3 : qh0 2 lr_T 3 lr_d_2_3 := jc0 (nl_not := 34) (nl_bin := 0) (next_not := lr_d_1_3) (next_bin := []) (nx_not := lr_x_1_3) (nx_bin := []) (fx0 lr_P 4 [152042816]) lr_cfg (fun _ => lr_l_1_3) (fun _ => kh0 2 lr_T 2) lr_n_1_3 rfl rfl rfl (by decide +kernel)
def lr_x_2_3 := p9 lr_d_2_3
theorem lr_n_2_3 : 1 = lr_d_2_3.length := rfl
def lr_d_2_4_0 : LLN := [[w3,w72,w41,w116,w103],[w0,w72,w43,w116,w103],[w3,w108,w72,w116,w103],[w3,w4,w112,w116,w103],[w3,w4,w107,w8,w116],[w3,w105,w4,w116,w103],[w3,w72,w4,w107,w116],[w108,w43,w8,w116,w103],[w108,w72,w43,w116,w103],[w4,w112,w43,w116,w103],[w4,w107,w43,w8,w116],[w4,w43,w141,w116,w103],[w4,w43,w142,w116,w103],[w72,w4,w43,w116,w103],[w4,w43,w143,w116,w103],[w4,w43,w144,w116,w103],[w105,w4,w43,w116,w103],[w121,w43,w125,w134,w129],[w121,w4,w43,w116,w103],[w72,w43,w116,w103,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_4_0 : qh0 2 lr_T 4 lr_d_2_4_0 := jc0 (nl_not := 122) (nl_bin := 1) (next_not := lr_d_1_4) (next_bin := lr_d_2_3) (nx_not := lr_x_1_4) (nx_bin := lr_x_2_3) (fx0 lr_P 103 [17410634792075063549,76303972379455808,2234330844899696880,5904501621302292482,2274863174990696944,7057423954949898268,3387834958318949104,1310270421126610961,2175030743622938688,8499419487457545280,71375832504078289]) lr_cfg (fun _ => lr_l_1_4) (fun _ => lr_l_2_3) lr_n_1_4 lr_n_2_3 rfl rfl (by decide +kernel)
def lr_d_2_4_1 : LLN := [[w72,w4,w107,w43,w116],[w72,w43,w145,w116,w103],[w72,w43,w14,w116,w103],[w72,w43,w116,w146,w103],[w121,w2,w43,w119,w129],[w121,w72,w43,w120,w129],[w3,w121,w2,w116,w129],[w149,w3,w121,w2,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_4_1 : qh0 2 lr_T 4 lr_d_2_4_1 := jc0 (nl_not := 122) (nl_bin := 1) (next_not := lr_d_1_4) (next_bin := lr_d_2_3) (nx_not := lr_x_1_4) (nx_bin := lr_x_2_3) (fx0 lr_P 43 [2111911166822576384,6851369219930132288,17383911970209796118,18435273787768634723,16928599]) lr_cfg (fun _ => lr_l_1_4) (fun _ => lr_l_2_3) lr_n_1_4 lr_n_2_3 rfl rfl (by decide +kernel)
def lr_d_2_4 : LLN := (lr_d_2_4_0 ++ lr_d_2_4_1)
theorem lr_l_2_4 : qh0 2 lr_T 4 lr_d_2_4 := (zh0 lr_l_2_4_0 lr_l_2_4_1)
def lr_x_2_4 := p9 lr_d_2_4
theorem lr_n_2_4 : 28 = lr_d_2_4.length := rfl
def lr_d_2_5_0 : LLN := [[w3,w72,w41,w125,w134,w103],[w3,w72,w2,w41,w119,w103],[w3,w72,w41,w120,w103],[w0,w72,w43,w125,w134,w103],[w0,w72,w2,w43,w119,w103],[w0,w72,w43,w120,w103],[w0,w72,w198,w2,w119,w103],[w0,w3,w72,w2,w116,w103],[w0,w72,w2,w119,w199,w103],[w0,w3,w121,w2,w119,w103],[w3,w72,w2,w120,w200,w103],[w3,w4,w2,w8,w201,w103],[w3,w105,w4,w8,w120,w103],[w3,w108,w2,w8,w119,w103],[w3,w108,w72,w8,w120,w103],[w3,w108,w72,w125,w134,w103],[w3,w108,w72,w2,w119,w103],[w3,w108,w72,w120,w103],[w3,w4,w112,w125,w134,w103],[w3,w4,w107,w125,w8,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_0 : qh0 2 lr_T 5 lr_d_2_5_0 := jc0 (nl_not := 187) (nl_bin := 28) (next_not := lr_d_1_5) (next_bin := lr_d_2_4) (nx_not := lr_x_1_5) (nx_bin := lr_x_2_4) (fx0 lr_P 151 [653018718513721597,17294965700369101041,12370047507145363376,40797416556790013,9203983287718027505,5456409653531057692,16208737697836130544,17301720365496598481,2445754199499083777,1986886248155825,3521551030360673041,2243652368367374834,1154081768295940097,2166759813339680528,10088276419278715708,1081017913096933136,6]) lr_cfg (fun _ => lr_l_1_5) (fun _ => lr_l_2_4) lr_n_1_5 lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5_1 : LLN := [[w3,w4,w43,w8,w116,w103],[w3,w4,w2,w112,w119,w103],[w3,w72,w4,w112,w120,w103],[w3,w4,w2,w107,w8,w119],[w3,w72,w4,w107,w8,w120],[w3,w105,w4,w125,w134,w103],[w3,w72,w4,w107,w125,w134],[w3,w72,w4,w43,w116,w103],[w3,w72,w4,w2,w201,w103],[w3,w105,w4,w2,w119,w103],[w3,w105,w72,w4,w120,w103],[w3,w72,w4,w107,w120,w103],[w3,w72,w4,w2,w107,w119],[w3,w72,w4,w107,w120],[w4,w2,w43,w8,w201,w103],[w105,w4,w43,w8,w120,w103],[w108,w43,w125,w8,w134,w103],[w108,w2,w43,w8,w119,w103],[w108,w72,w43,w8,w120,w103],[w108,w72,w43,w125,w134,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_1 : qh0 2 lr_T 5 lr_d_2_5_1 := jc0 (nl_not := 187) (nl_bin := 28) (next_not := lr_d_1_5) (next_bin := lr_d_2_4) (nx_not := lr_x_1_5) (nx_bin := lr_x_2_4) (fx0 lr_P 153 [3521556725337361183,17365898794542014706,18018650393961115552,1153536547950235778,1192328220222929680,18306860635310453007,1121661796309991650,6849992658938446065,1153084168155959296,1950357749821927857,18139952846333038507,13695216373055217876,3386824636376353466,17366034184701415686,17297216830324019392,14285137371884228691,127240]) lr_cfg (fun _ => lr_l_1_5) (fun _ => lr_l_2_4) lr_n_1_5 lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5_2 : LLN := [[w108,w72,w2,w43,w119,w103],[w108,w72,w43,w120,w103],[w4,w43,w125,w8,w119,w103],[w72,w4,w43,w8,w116,w103],[w4,w112,w43,w125,w134,w103],[w4,w107,w43,w125,w8,w134],[w4,w43,w125,w141,w134,w103],[w4,w43,w125,w8,w116,w103],[w4,w43,w8,w116,w103],[w4,w2,w112,w43,w119,w103],[w72,w4,w112,w43,w120,w103],[w4,w2,w107,w43,w8,w119],[w72,w4,w107,w43,w8,w120],[w4,w2,w43,w141,w119,w103],[w72,w4,w43,w141,w120,w103],[w4,w43,w8,w119,w116,w103],[w4,w43,w8,w120,w116,w103],[w72,w43,w8,w120,w146,w103],[w105,w4,w43,w125,w134,w103],[w121,w43,w125,w9,w103,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_2 : qh0 2 lr_T 5 lr_d_2_5_2 := jc0 (nl_not := 187) (nl_bin := 28) (next_not := lr_d_1_5) (next_bin := lr_d_2_4) (nx_not := lr_x_1_5) (nx_bin := lr_x_2_4) (fx0 lr_P 159 [13483214467820286208,2286609989887727423,48712800805120944,17368345607513931524,4643475136193695777,1652975273793093772,17901527367000543729,8138601638715658499,2238522042832974879,1162486916757520386,454599709890204913,1085103644861332401,1035735490804912192,5697124524190199812,779550381201100567,631643175299852016,136307697]) lr_cfg (fun _ => lr_l_1_5) (fun _ => lr_l_2_4) lr_n_1_5 lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5_3 : LLN := [[w121,w4,w43,w125,w134,w103],[w72,w4,w43,w125,w202,w103],[w72,w43,w125,w134,w103,w129],[w72,w4,w107,w43,w125,w134],[w72,w4,w43,w139,w103,w203],[w72,w4,w43,w125,w204,w103],[w72,w4,w43,w125,w119,w103],[w72,w43,w125,w134,w145,w103],[w72,w4,w43,w125,w116,w103],[w72,w4,w43,w134,w116,w103],[w72,w4,w43,w116,w103],[w72,w4,w2,w43,w201,w103],[w105,w4,w2,w43,w119,w103],[w105,w72,w4,w43,w120,w103],[w72,w43,w161,w9,w103,w129],[w72,w4,w43,w161,w134,w103],[w121,w72,w2,w43,w134,w129],[w121,w4,w2,w43,w119,w103],[w121,w72,w4,w43,w120,w103],[w72,w4,w2,w43,w126,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_3 : qh0 2 lr_T 5 lr_d_2_5_3 := jc0 (nl_not := 187) (nl_bin := 28) (next_not := lr_d_1_5) (next_bin := lr_d_2_4) (nx_not := lr_x_1_5) (nx_bin := lr_x_2_4) (fx0 lr_P 156 [4614816886126330880,1436939394033324172,17333443406191523871,17664227158898507858,14123308158365728785,17433716234898239752,288251203085190144,8019027602031188335,17302743989791856122,12756376676686241666,17294035809988448262,8002918580136645107,5693693428353810435,4683799628225837242,1950410485357752080,10017958583099128607]) lr_cfg (fun _ => lr_l_1_5) (fun _ => lr_l_2_4) lr_n_1_5 lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5_4 : LLN := [[w72,w2,w43,w119,w103,w129],[w72,w43,w120,w103,w129],[w72,w4,w107,w43,w120,w103],[w72,w4,w2,w107,w43,w119],[w72,w4,w107,w43,w120],[w72,w2,w43,w14,w119,w103],[w72,w4,w2,w43,w116,w103],[w72,w4,w43,w119,w116,w103],[w72,w4,w43,w120,w116,w103],[w72,w43,w120,w146,w103],[w4,w43,w205,w120,w103],[w4,w43,w143,w8,w120,w103],[w4,w43,w143,w120,w103],[w3,w4,w206,w2,w8,w119],[w3,w4,w2,w141,w116,w103],[w3,w4,w2,w143,w116,w103],[w3,w4,w2,w144,w116,w103],[w3,w72,w4,w206,w2,w126],[w3,w72,w4,w206,w2,w119],[w3,w121,w2,w125,w134,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_4 : qh0 2 lr_T 5 lr_d_2_5_4 := jc0 (nl_not := 187) (nl_bin := 28) (next_not := lr_d_1_5) (next_bin := lr_d_2_4) (nx_not := lr_x_1_5) (nx_bin := lr_x_2_4) (fx0 lr_P 173 [10043574930725995536,7058090229568416512,6849984622730326831,17349256715739771156,13479629907983196242,4687045152680359215,1900309036347230991,68100756367999279,5381811141865074452,12370124773375585041,12392531853786677387,1154235423905611840,76636096485370654,73448415160176704,17399639638022231391,1225057297132160145,4825642008746659904]) lr_cfg (fun _ => lr_l_1_5) (fun _ => lr_l_2_4) lr_n_1_5 lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5_5 : LLN := [[w3,w121,w4,w2,w116,w103],[w3,w72,w2,w162,w134,w129],[w3,w72,w2,w116,w103,w129],[w3,w72,w2,w145,w116,w103],[w3,w72,w2,w116,w146,w103],[w3,w121,w72,w2,w119,w129],[w3,w121,w2,w119,w129],[w3,w121,w72,w2,w120,w129],[w3,w121,w4,w2,w207,w103],[w163,w3,w121,w4,w2,w119],[w0,w3,w72,w2,w126,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_5 : qh0 2 lr_T 5 lr_d_2_5_5 := jc0 (nl_not := 187) (nl_bin := 28) (next_not := lr_d_1_5) (next_bin := lr_d_2_4) (nx_not := lr_x_1_5) (nx_bin := lr_x_2_4) (fx0 lr_P 87 [307083835672039428,17404144286825967633,6845757904750255992,17404716559079776027,22359560820884610,18315896690289999889,17523234506570759490,17396576265364833346,14992633725987127493,2003]) lr_cfg (fun _ => lr_l_1_5) (fun _ => lr_l_2_4) lr_n_1_5 lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5 : LLN := ((lr_d_2_5_0 ++ (lr_d_2_5_1 ++ lr_d_2_5_2)) ++ (lr_d_2_5_3 ++ (lr_d_2_5_4 ++ lr_d_2_5_5)))
theorem lr_l_2_5 : qh0 2 lr_T 5 lr_d_2_5 := (zh0 (zh0 lr_l_2_5_0 (zh0 lr_l_2_5_1 lr_l_2_5_2)) (zh0 lr_l_2_5_3 (zh0 lr_l_2_5_4 lr_l_2_5_5)))
def lr_x_2_5 := p9 lr_d_2_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_2_5 : 111 = lr_d_2_5.length := by decide +kernel
def lr_d_2_6_0 : LLN := [[w3,w72,w41,w125,w9,w103],[w3,w72,w2,w41,w134,w103],[w3,w4,w41,w8,w120,w103],[w3,w72,w2,w125,w9,w103,w208],[w0,w72,w43,w125,w9,w103],[w0,w72,w2,w43,w134,w103],[w0,w4,w43,w8,w120,w103],[w0,w72,w198,w2,w134,w103],[w0,w3,w72,w2,w125,w134,w103],[w0,w3,w72,w2,w119,w103],[w0,w3,w72,w2,w120,w103],[w3,w4,w2,w8,w120,w200,w103],[w18,w4,w43,w8,w120,w103],[w163,w4,w43,w8,w120,w103],[w3,w105,w4,w2,w8,w134,w103],[w3,w108,w72,w2,w8,w134,w103],[w3,w108,w72,w125,w9,w103],[w3,w108,w72,w2,w9,w103,w164],[w3,w108,w72,w2,w134,w103],[w3,w108,w4,w8,w120,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_0 : qh0 2 lr_T 6 lr_d_2_6_0 := jc0 (nl_not := 197) (nl_bin := 111) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 347 [10127664254384405995,8929366455458926848,12752803335528052477,5497835644338835712,1140270471356304637,18090678507254629572,12734685212238217392,6605870206449611242,2697633778289393924,1225133632004207072,724934316349136619,14249688314190500126,12954058268689614019,14410025533597028603,7758348636977750272,18202487949339563,16209793233294790492,1192346559644966492,15852882850233666813,9011123480477830159,6989040703368984847,12683205340971913247,17567060845991559670,1097958894974996288,8952096958727376065,2163715373392662544,1129113908448886621,4887791924924659,12351999457313742685,13102861035915685227,17729281954562504117,17730672836511866864,369272362918413837,8876290373850008606,9498374188914253582,1224997919260646322,14179132376890065862,12358435602123690484,12734685174378137887,18065542358647237307,179838785]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_1 : LLN := [[w3,w4,w112,w125,w9,w103],[w3,w4,w107,w125,w8,w9,w103],[w3,w4,w43,w125,w8,w134,w103],[w3,w72,w4,w2,w112,w134,w103],[w3,w4,w2,w209,w8,w9,w103],[w3,w72,w4,w2,w107,w8,w134],[w3,w4,w2,w43,w8,w119,w103],[w3,w72,w4,w43,w8,w120,w103],[w3,w105,w4,w125,w9,w103],[w3,w72,w4,w107,w125,w9,w103],[w3,w72,w4,w43,w125,w134,w103],[w3,w105,w72,w4,w2,w134,w103],[w3,w72,w4,w2,w107,w9,w164],[w3,w72,w4,w2,w169,w9,w103],[w3,w72,w4,w2,w209,w9,w103],[w3,w72,w4,w2,w107,w134,w103],[w3,w72,w4,w2,w107,w134],[w3,w72,w4,w2,w43,w119,w103],[w3,w72,w4,w43,w120,w103],[w3,w170,w4,w43,w8,w120,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_1 : qh0 2 lr_T 6 lr_d_2_6_1 := jc0 (nl_not := 197) (nl_bin := 111) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 262 [1225133632072196075,585382129084093931,801466964581025985,2260913524102972959,1153203335884399099,15061183940790001435,6629317347246215171,3391231350798480927,9439297785084973064,18137879232413434415,17590869882285288387,14466090056436297490,6151554165904576520,1192345654453794283,10121259685593150779,17595397851879968528,3414204610376654818,1155524074254840575,275001756549459713,4968051193390834609,6670944617645478144,17574664235187572047,4970774150391676738,6985365936111234843,6898287566366308191,13504920984212938246,7780866638778182587,13267529374177976251,7202469201074698938,6587564948481466112,91]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_2 : LLN := [[w3,w4,w112,w8,w120,w103],[w3,w4,w107,w8,w120,w103],[w3,w4,w107,w8,w120],[w3,w4,w43,w141,w8,w120,w103],[w105,w4,w2,w43,w8,w134,w103],[w108,w43,w125,w8,w9,w103],[w108,w72,w2,w43,w8,w134,w103],[w108,w72,w43,w125,w9,w103],[w108,w72,w2,w43,w9,w103,w164],[w108,w72,w2,w43,w134,w103],[w108,w4,w43,w8,w120,w103],[w4,w43,w125,w8,w9,w103,w164],[w72,w43,w125,w8,w9,w103,w129],[w72,w4,w43,w125,w8,w134,w103],[w170,w4,w43,w125,w8,w9,w103],[w4,w112,w43,w125,w9,w103],[w4,w107,w43,w125,w8,w9,w103],[w4,w43,w125,w8,w9,w103,w203],[w4,w43,w125,w141,w9,w103],[w4,w43,w125,w8,w134,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_2 : qh0 2 lr_T 6 lr_d_2_6_2 := jc0 (nl_not := 197) (nl_bin := 111) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 305 [15039157296012148573,3409776691744846005,1154468920864485617,6704554775270002689,13453863143612463965,17714264516299796725,6754180155676098596,6754095125478882141,12347651115975682907,13390887249325915,64664162995798383,445809041429184272,12759226113575026352,284008341505819374,2163204903094149376,17199546081819312107,28138361985677235,2165026495323444721,14106893682360671249,18137065933806761156,28423139546258547,13094975746447962593,16913056555534629562,1005798529727775745,14123435701576679565,631630006476279816,632974893706511632,3413364948228329744,103390379252183296,1005805553593616580,1233433006325825677,10110087485744932171,213387809104453772,286208234798297455,2879]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_3 : LLN := [[w4,w43,w161,w8,w9,w103],[w4,w2,w107,w43,w8,w9,w164],[w4,w2,w169,w43,w8,w9,w103],[w72,w4,w2,w112,w43,w134,w103],[w4,w2,w43,w209,w8,w9,w103],[w72,w4,w2,w107,w43,w8,w134],[w72,w4,w2,w43,w141,w134,w103],[w72,w4,w2,w43,w8,w119,w103],[w4,w2,w43,w8,w119,w103],[w72,w4,w43,w8,w120,w103],[w105,w4,w43,w125,w9,w103],[w121,w4,w43,w125,w9,w103],[w72,w4,w43,w125,w9,w103,w164],[w72,w43,w125,w9,w103,w129],[w72,w4,w107,w43,w125,w9,w103],[w72,w4,w43,w125,w9,w103,w203],[w72,w4,w43,w125,w134,w103],[w105,w72,w4,w2,w43,w134,w103],[w72,w4,w43,w161,w9,w103],[w121,w72,w2,w43,w9,w103,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_3 : qh0 2 lr_T 6 lr_d_2_6_3 := jc0 (nl_not := 197) (nl_bin := 111) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 283 [13066368714450160384,1205564953134567685,2589587382231822447,17586580722319109904,17294490045677371398,18296307098541078,32916945136890865,17370386302569087041,18077367948713788566,9655635480568414084,3395168780948725771,12699912296360639414,16572753693906303957,8430390023370289503,39561145605021885,17720361294259508497,1225133632720592915,4612318605956447061,12682804964900147340,13357653478060362830,16999835063829067966,5839131592505604463,6863222551691743211,14138754027067437035,2590483565549455560,17964746144717321791,742830058761768758,16196338849124933521,6320022596285973681,5697124999663801407,78048943358971]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_4 : LLN := [[w121,w72,w4,w2,w43,w134,w103],[w72,w4,w2,w43,w101,w103,w164],[w72,w4,w2,w43,w54,w103,w164],[w72,w4,w2,w107,w43,w9,w164],[w72,w4,w2,w169,w43,w9,w103],[w72,w2,w43,w134,w103,w129],[w72,w4,w2,w43,w209,w9,w103],[w72,w4,w2,w107,w43,w134,w103],[w72,w4,w2,w107,w43,w134],[w72,w4,w2,w43,w119,w103],[w72,w4,w43,w120,w103],[w170,w4,w43,w161,w8,w9,w103],[w170,w4,w43,w8,w120,w103],[w4,w2,w43,w205,w134,w103],[w4,w43,w8,w120,w103,w129],[w4,w112,w43,w8,w120,w103],[w4,w107,w43,w8,w120,w103],[w4,w107,w43,w8,w120],[w4,w43,w141,w8,w120,w103],[w4,w43,w8,w120,w146,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_4 : qh0 2 lr_T 6 lr_d_2_6_4 := jc0 (nl_not := 197) (nl_bin := 111) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 360 [17455701080238460928,8002968006176305078,17371527322446826320,3886905558732475142,314978131108366064,5733381411261448225,17563910208648877820,8016689139397921655,5517195687420240128,46713584211594607,6655278242271185231,2163348219952352332,5040441750209195793,10328442509260749679,17428961172372043255,9165102027898754230,13507415391974962425,13222475861535142671,122085091778691007,1154052841406464320,15038380817962982174,13911632261555076059,17829470547970482244,12330310442021833958,13536333389962591343,16643824691990739642,17713185834664659885,6871837047890444373,15770405046842241265,33765800494940389,12347699180560822753,13536613012954131803,8024588804274492149,17715958870266941453,10589575388516482916,6583624241535343451,12817559020624677167,17706946189187152565,12322108879896578864,12370000489544224772,13455580375955406399,13465621787420842683,2736]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_5 : LLN := [[w3,w4,w171,w8,w120,w103],[w3,w4,w2,w8,w120,w210,w103],[w3,w4,w173,w8,w120,w103],[w3,w72,w211,w2,w101,w103],[w3,w72,w2,w14,w8,w119,w103],[w3,w72,w2,w14,w119,w103],[w3,w4,w2,w142,w8,w212,w103],[w3,w4,w2,w8,w212,w103],[w3,w4,w2,w142,w212,w103],[w3,w4,w206,w2,w8,w9,w164],[w3,w72,w4,w206,w2,w8,w134],[w3,w4,w198,w2,w8,w119,w103],[w3,w4,w2,w125,w8,w119,w103],[w3,w72,w4,w2,w8,w116,w103],[w3,w4,w2,w125,w141,w134,w103],[w3,w4,w2,w125,w8,w116,w103],[w3,w4,w2,w8,w116,w103],[w3,w121,w4,w2,w8,w119,w103],[w3,w4,w2,w141,w101,w164],[w3,w72,w4,w2,w141,w119,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_5 : qh0 2 lr_T 6 lr_d_2_6_5 := jc0 (nl_not := 197) (nl_bin := 111) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 254 [2166241079073472363,16572419439697070955,1188084280196950891,51218262647082768,12733277820174794769,15408427058357255125,1153222634506347957,17367144031740618673,18090696921172738224,15883489846481715376,21885778967927772,15981830090838368273,15065068592155181239,17294121918522645958,290746063319776210,290761223497062783,21072988586641601,1172865349781593857,10092650738861801612,22359039366260464,15361515584327974929,17910725203456754682,11316966421222919109,6714652768508838987,15980971600946429230,2634939847]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_6 : LLN := [[w3,w4,w2,w141,w119,w103],[w3,w72,w4,w2,w141,w120,w103],[w3,w4,w2,w8,w119,w199,w103],[w3,w4,w2,w8,w119,w116,w103],[w3,w4,w2,w8,w120,w116,w103],[w3,w72,w2,w8,w120,w146,w103],[w3,w72,w4,w206,w2,w101,w103],[w3,w72,w4,w198,w2,w126,w103],[w3,w72,w4,w206,w2,w9,w164],[w3,w72,w4,w206,w2,w134,w103],[w3,w72,w4,w206,w2,w134],[w3,w72,w4,w198,w2,w119,w103],[w3,w121,w2,w125,w9,w103,w129],[w3,w121,w4,w2,w125,w134,w103],[w3,w72,w4,w2,w125,w202,w103],[w3,w72,w2,w162,w9,w103,w129],[w3,w72,w2,w125,w134,w103,w129],[w3,w72,w4,w2,w162,w134,w103],[w3,w72,w4,w2,w125,w204,w103],[w3,w72,w4,w2,w125,w119,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_6 : qh0 2 lr_T 6 lr_d_2_6_6 := jc0 (nl_not := 197) (nl_bin := 111) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 212 [9651515130487262303,1044208356888961247,13573685951922704388,15098581637914160374,5697245943431617994,3022197945325517528,1841708434648409841,2238307707756527167,16848248814572939767,17298607929856232944,6650797406910987218,11021933091515080196,119327818543468108,13908409739355611377,1154056184216940808,20968820382306444,1172856814991116481,10092638780998021377,9203088794338823952,12789971222574155953,15208539329119977537,7916259355337490502]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_7 : LLN := [[w3,w72,w2,w125,w134,w145,w103],[w3,w72,w4,w2,w125,w116,w103],[w3,w72,w4,w2,w134,w116,w103],[w3,w72,w4,w2,w116,w103],[w3,w72,w2,w161,w9,w103,w129],[w3,w72,w4,w2,w161,w134,w103],[w3,w121,w72,w4,w2,w126,w103],[w3,w121,w4,w2,w101,w164],[w3,w121,w72,w2,w134,w129],[w3,w121,w72,w4,w2,w213,w103],[w3,w121,w4,w2,w9,w119,w103],[w3,w121,w72,w4,w2,w119,w103],[w3,w121,w4,w2,w134,w119,w103],[w3,w121,w4,w2,w119,w103],[w3,w121,w72,w4,w2,w120,w103],[w0,w3,w72,w2,w101,w103,w164],[w3,w72,w4,w2,w126,w164],[w3,w72,w4,w2,w174,w103],[w3,w72,w2,w119,w103,w129],[w3,w72,w2,w120,w103,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_7 : qh0 2 lr_T 6 lr_d_2_6_7 := jc0 (nl_not := 197) (nl_bin := 111) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 269 [10023041617030070532,5103544928249319428,10023036188251586816,1706768537137201791,9182194187660935409,4735213397421250266,299687559136608528,1155705468944656,1233428068953477377,15372990425865338112,4031495727277425351,17329723321099666543,18800064662523705,1154102344378159376,17857055097086603520,11487829226536567865,8007946663481172041,9054472203637967355,1953160296814085245,4400035158014098047,340300787965709181,15479856245195673886,13400136025414031065,15208645006440078852,15860546734729933046,6902326909561016324,15904447238457916869,16213036417720733919,13166132273500190387,4298097276920]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_8 : LLN := [[w3,w72,w4,w2,w119,w199,w103],[w3,w72,w4,w2,w119,w116,w103],[w3,w72,w4,w2,w126,w119,w103],[w3,w72,w4,w2,w120,w116,w103],[w3,w72,w2,w120,w146,w103],[w3,w4,w2,w205,w120,w103],[w3,w4,w2,w143,w8,w120,w103],[w3,w4,w2,w143,w120,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_8 : qh0 2 lr_T 6 lr_d_2_6_8 := jc0 (nl_not := 197) (nl_bin := 111) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (fx0 lr_P 108 [15050750616641998852,18113224534453667543,13245368047867124760,17370388630929799359,19906325422535050,11496470565895975393,318364189510383288,16640817850752172304,1224996969467870059,1154165796108287855,1150655478437384193,220545484277743539]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def lr_d_2_6 : LLN := (((lr_d_2_6_0 ++ lr_d_2_6_1) ++ (lr_d_2_6_2 ++ lr_d_2_6_3)) ++ ((lr_d_2_6_4 ++ lr_d_2_6_5) ++ (lr_d_2_6_6 ++ (lr_d_2_6_7 ++ lr_d_2_6_8))))
set_option maxRecDepth 16384 in
theorem lr_l_2_6 : qh0 2 lr_T 6 lr_d_2_6 := (zh0 (zh0 (zh0 lr_l_2_6_0 lr_l_2_6_1) (zh0 lr_l_2_6_2 lr_l_2_6_3)) (zh0 (zh0 lr_l_2_6_4 lr_l_2_6_5) (zh0 lr_l_2_6_6 (zh0 lr_l_2_6_7 lr_l_2_6_8))))
def lr_x_2_6 := p9 lr_d_2_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_2_6 : 168 = lr_d_2_6.length := by decide +kernel
def lr_d_2_7_0 : LLN := [[w3,w72,w2,w41,w9,w103],[w3,w4,w2,w182,w8,w9,w103],[w3,w4,w2,w41,w8,w134,w103],[w3,w72,w2,w9,w103,w208],[w0,w72,w2,w43,w9,w103],[w0,w4,w2,w43,w8,w134,w103],[w0,w72,w2,w9,w103,w214],[w0,w72,w198,w2,w9,w103],[w0,w3,w72,w2,w125,w9,w103],[w0,w3,w121,w72,w2,w9,w103],[w0,w3,w72,w2,w134,w103],[w0,w3,w4,w2,w8,w120,w103],[w3,w4,w215,w2,w8,w9,w103],[w3,w4,w216,w2,w141,w9,w103],[w3,w4,w216,w2,w8,w134,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_0 : qh0 2 lr_T 7 lr_d_2_7_0 := jc0 (nl_not := 165) (nl_bin := 168) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 519 [1156034981983686610,14389602231495941665,14390060496844207043,652779817443012131,12869917885570489872,6241824103559967273,1225050525478398988,7261650955151670031,7569312151698623499,7210078345404311823,76565749647592134,17469708893693092112,2461829200591699872,13772616981559047103,6987353642447839939,17849935634056614144,12882462912567347296,1097803552697598919,2162026115493659585,10720340605638806289,16487132243604606825,10236542383773713408,13390731438379978280,9848471596127783076,1116897142286502840,1043513674537369884,13598537608651840925,17077698994357712828,12758707402666147871,11597467401084976823,13293367941127727995,140394113299507132,1224997919227071232,13293267633979242619,4340377655774509959,17726217042189356667,7899144494632730736,17753970864571191542,3199522720413869760,14033814560254730044,12682914760362881986,12732205011954626806,1094650509501876474,17622492344772785855,18176364729351958496,16160239890409996144,11192101985255817489,16160241174812080837,5820714824297742609,3130550284136576338,14296132887698858054,14611488135854405227,7113078712379942326]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_1 : LLN := [[w3,w4,w215,w216,w2,w9,w103],[w3,w4,w216,w2,w134,w103],[w3,w4,w217,w2,w8,w134],[w4,w2,w43,w8,w9,w103,w218],[w18,w4,w2,w43,w8,w134,w103],[w163,w4,w2,w43,w8,w134,w103],[w3,w105,w4,w2,w8,w9,w103],[w3,w184,w4,w2,w8,w9,w103],[w3,w108,w72,w2,w8,w9,w103],[w3,w108,w72,w2,w9,w103],[w3,w108,w4,w2,w8,w134,w103],[w3,w4,w43,w125,w8,w9,w103],[w3,w72,w4,w2,w112,w9,w103],[w3,w72,w4,w2,w107,w8,w9,w103],[w3,w72,w4,w2,w43,w8,w134,w103],[w3,w72,w4,w43,w125,w9,w103],[w3,w105,w72,w4,w2,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_1 : qh0 2 lr_T 7 lr_d_2_7_1 := jc0 (nl_not := 165) (nl_bin := 168) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 525 [8451867817677816907,3122583710254125653,10850967073561108553,14721879851364957334,8028998543220651631,16797865726022626502,835881427570432963,7834969182343425996,17370911853976162560,12230880344818085638,12662674599990513887,16163977344256576507,7858776234199179537,1061834799477344666,1233424583756939281,13373733742835338134,17900327188001060277,9923700599475527745,12733272866598021275,16181981301221894736,2493632663447798033,7634200304816568754,16145719176517236383,9370878612317176081,13023425918726250690,15568368539826111431,1224997919327750431,13555689173198884584,4340479939015066567,801521759306923131,814038144186847518,14611438566053399705,10347899280631842228,18352175215697589956,5831793257831238738,17361023421399348715,5977942697216559117,17435706799527542559,15819042198726447584,8613225501043907340,5890626790029928485,13191044476819178234,14208252226689167859,1153536200463561456,17709313801021121990,12911653211575230274,10127543323722789630,16999787806353330432,3452957712964501173,16950354922404360639,16354828582517683691,9491401640188646368,11897132938473847614,162681052933973]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_2 : LLN := [[w3,w72,w4,w2,w43,w9,w103,w164],[w3,w72,w4,w2,w107,w9,w103],[w3,w72,w4,w2,w43,w134,w103],[w3,w170,w4,w2,w43,w8,w134,w103],[w3,w4,w2,w179,w8,w9,w103],[w3,w4,w2,w112,w8,w9,w103,w185],[w3,w4,w2,w112,w8,w134,w103],[w3,w4,w2,w107,w8,w134,w103],[w3,w4,w2,w107,w8,w134],[w3,w4,w2,w43,w141,w8,w134,w103],[w3,w4,w43,w8,w120,w103],[w105,w4,w2,w43,w8,w9,w103],[w184,w4,w2,w43,w8,w9,w103],[w108,w72,w2,w43,w8,w9,w103],[w108,w72,w2,w43,w9,w103],[w108,w4,w2,w43,w141,w8,w9,w103],[w108,w4,w2,w43,w8,w134,w103],[w72,w4,w43,w125,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_2 : qh0 2 lr_T 7 lr_d_2_7_2 := jc0 (nl_not := 165) (nl_bin := 168) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 529 [3657997151944838959,17941079018148364792,12891572625550204933,11672573045897706371,13816125234844936767,2164330989262928817,10834694301623999505,17710964065521340687,17710717134340439813,13814017779761658289,19410509025703375,17709764916119917809,4467869924077558627,5932570798800063249,1158821143537378715,6876169072874950656,13167606192765210630,17960913641555409856,12454138589395422082,16213050999368432911,845563387618336257,14246626791356415164,13095560891416142004,7204573234137377893,14752767961349611776,13500873300145650780,17523308630136110172,3444228748050385940,17705197613452999609,15418407279681911698,2663417801318285072,17712663379033414747,6754239433502949412,13507129493373132651,2282020694234939279,12354212384198556598,14956379415147886143,18137543210326940602,2161922154488130674,3844298447268280337,9823907877502367227,1288054722353037359,11466763609132317105,12968133947655612918,12887938910301262304,4340479704945849284,4600442363998156936,9804618443449769483,13297026298308584155,4340479397849187271,17121542503152763,2163780768529122289,5479492192395283473,14505052454870802479,7802755516793615557,14466770495256969567,5715597611307703816,13741984736882177205,9655102833705464755]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_3 : LLN := [[w4,w43,w125,w8,w9,w103],[w121,w4,w2,w43,w8,w9,w103],[w72,w4,w2,w43,w8,w9,w103,w164],[w4,w2,w43,w8,w9,w103,w164],[w72,w170,w4,w2,w43,w8,w9,w103],[w72,w2,w43,w8,w9,w103,w129],[w72,w4,w2,w112,w43,w9,w103],[w72,w4,w2,w107,w43,w8,w9,w103],[w72,w4,w2,w43,w141,w9,w103],[w72,w4,w2,w43,w8,w134,w103],[w72,w4,w43,w125,w9,w103],[w105,w72,w4,w2,w43,w9,w103],[w121,w72,w4,w2,w43,w9,w103],[w72,w4,w2,w43,w9,w103,w164],[w72,w170,w4,w2,w43,w9,w103],[w72,w2,w43,w9,w103,w129],[w72,w4,w2,w107,w43,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_3 : qh0 2 lr_T 7 lr_d_2_7_3 := jc0 (nl_not := 165) (nl_bin := 168) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 523 [12759226113570463488,1953413378482050814,13742821531075917647,1016421791413236145,2012005076970497013,2162936257934638127,819575221082495761,4683844378120967435,12849428160995324160,1233428110814220221,12229193679063412847,13464401872300733023,13046932587259100079,4760587223220188413,2056848663877063136,12871789905602285195,9653465874786556973,6307142329997529344,2016308327503897218,1154978763886622885,5919412298353431151,2162936257935138779,13088958405526115601,13814825201772417620,2162999891966571505,13848501722623707921,1992195703731126197,18424474229383011135,4610555265036144548,1155394049213063331,17536824404501811025,12803984148891953989,1953413479566063537,17418339309798208575,1156931977897581382,6508178331688850353,13184378653825873141,6141521209699931104,6869426611007541327,387122406024914259,17325084984309911838,8864204080184319750,18266498647647202746,1242432470188271847,12948103730662801474,755332731860138023,13311566417649475856,10064541375520752888,153838753393730094,4895711871769895198,9812830664288401653,13513081450195006386,9960287]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_4 : LLN := [[w72,w4,w2,w43,w134,w103],[w184,w170,w4,w2,w43,w8,w9,w103],[w121,w170,w4,w2,w43,w8,w9,w103],[w170,w2,w43,w8,w9,w103,w129],[w170,w4,w2,w112,w43,w8,w9,w103],[w170,w4,w2,w107,w43,w8,w9,w103],[w170,w4,w2,w43,w141,w8,w9,w103],[w170,w4,w2,w43,w8,w134,w103],[w4,w2,w43,w205,w8,w9,w103],[w4,w2,w43,w205,w9,w103],[w4,w2,w43,w8,w134,w103,w129],[w4,w2,w179,w43,w8,w9,w103],[w4,w2,w112,w43,w8,w9,w103,w185],[w4,w2,w43,w8,w9,w103,w185],[w4,w2,w112,w43,w8,w134,w103],[w184,w4,w2,w107,w43,w8,w9,w103],[w4,w2,w179,w107,w43,w8,w9,w103],[w4,w2,w107,w43,w141,w8,w9,w103],[w4,w2,w107,w43,w8,w134,w103],[w4,w2,w107,w43,w8,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_4 : qh0 2 lr_T 7 lr_d_2_7_4 := jc0 (nl_not := 165) (nl_bin := 168) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 439 [12804032825593500128,9943877289780397809,18130717270750242143,18424718380704438798,10951452454735780838,580582657491036,17370395092739752001,15129580023425401962,5692831584934825244,751838355156963337,1152992974391964176,330435206759431605,18115084937002160414,13472506971170712075,2511620175244103685,15783985444412086706,297536650258882394,17678086686122316062,15733078268387331441,16160253637495294196,18057322466648232209,10428379357110132480,27179453948447820,2670949104842637329,6578364853878633803,1113804115004551184,1233428557975326733,11226644781990342767,18135352862467493370,11888306752170540986,834568671726735840,18125014945184150927,6408881506938633487,73660750900433152,1178723803853764081,412039186753799665,6562059170281692688,17358474629227437993,14681945575165512714,4592578774233471909,6650774704733560324,14721347219608919996,7808104565591493723,13550131417684751007,2585758155979612]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_5 : LLN := [[w4,w2,w43,w141,w8,w134,w103],[w4,w43,w8,w120,w103],[w3,w4,w2,w186,w8,w9,w103],[w3,w4,w2,w171,w8,w134,w103],[w18,w3,w4,w2,w8,w120,w103],[w3,w4,w2,w173,w8,w134,w103],[w163,w3,w4,w2,w8,w120,w103],[w3,w219,w4,w2,w8,w9,w103],[w3,w72,w211,w2,w8,w9,w103],[w3,w72,w4,w2,w220,w9,w103],[w3,w219,w72,w4,w2,w9,w103],[w3,w72,w211,w2,w9,w103],[w3,w121,w2,w14,w8,w9,w103],[w3,w72,w2,w14,w141,w9,w103],[w3,w72,w2,w14,w8,w134,w103],[w3,w121,w72,w2,w14,w9,w103],[w3,w72,w2,w14,w134,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_5 : qh0 2 lr_T 7 lr_d_2_7_5 := jc0 (nl_not := 165) (nl_bin := 168) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 519 [10786424436570394880,6623767003132969791,17347784081965762959,17429212326820619864,17811715528059739413,17939482802714017543,17037950625256243087,8009948739663743375,2958285589329088523,16544908167305599829,1153008802782169521,7318183441739598017,2202767158691598091,12397124215274274502,1156421709690420495,17035722571445571585,7726196402957646463,8027379185903201387,1154433749417899702,6560449116987580446,14663539358655208203,13532126868203267516,1153220603972096352,13510617922445994782,2259517745549867734,13602472754480068017,2163000776670796789,12419160339576381457,9419935201478357173,13972542165504564740,12829673600597036144,9419924407444094135,903096046875385348,6030920795519682648,1432224031842615221,1972494427599474689,16161214894716564763,1043441751015031057,14662416548381652335,22341675699043275,11191746205731983121,1225066369622590181,5933018696333196047,1968568170089526610,16190716702525245739,13092684346700181777,18026761628570522081,49815638031336693,1953248681447990545,1225059548421006677,1016574439207271183,15050802294322030953,17612946744752638]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_6 : LLN := [[w3,w4,w2,w221,w8,w9,w103],[w3,w4,w2,w142,w141,w9,w103],[w3,w4,w2,w142,w8,w134,w103],[w3,w4,w2,w221,w142,w9,w103],[w3,w4,w2,w142,w134,w103],[w3,w4,w198,w2,w8,w9,w103,w164],[w3,w72,w4,w206,w2,w8,w9,w103],[w3,w72,w4,w198,w2,w8,w134,w103],[w3,w4,w2,w125,w8,w9,w103,w164],[w3,w72,w2,w125,w8,w9,w103,w129],[w3,w72,w4,w2,w125,w8,w134,w103],[w3,w170,w4,w2,w125,w8,w9,w103],[w3,w4,w2,w162,w8,w9,w103],[w3,w4,w2,w125,w8,w9,w103,w203],[w3,w4,w2,w125,w141,w9,w103],[w3,w4,w2,w125,w8,w134,w103],[w3,w121,w4,w2,w8,w9,w164],[w3,w121,w72,w4,w2,w8,w134,w103],[w3,w4,w2,w161,w8,w9,w103],[w3,w121,w4,w2,w8,w9,w187]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_6 : qh0 2 lr_T 7 lr_d_2_7_6 := jc0 (nl_not := 165) (nl_bin := 168) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 419 [6292955012323607627,11578954392817743259,6129748742112562011,6135347335788646594,1432163374429051738,833641743539331505,10375464451706723867,309519939605079482,13059122069805859088,329530597441224275,16793390404742283536,5628125770664698291,334031288871547663,5330604117821758831,17532794897349456499,17295009976248737545,17768558676275102167,13064728183100736567,4674981972122365347,2933620064877841424,6849984658256595851,21267982729212344,2475382991964080321,1288062547572292173,14533649927889057105,1155385528872012634,16203763815830255503,2164200352474510832,16517884865685048081,14465861090006507429,14322275508292754952,18068641685947134389,13401124559787188169,15200723927595615307,1152994851592991973,5232933364896477440,2591059697511555328,818188052514690421,1233428737957672203,11912519460840346080,91]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_7 : LLN := [[w3,w121,w4,w2,w8,w134,w103],[w3,w72,w4,w2,w141,w9,w164],[w3,w222,w4,w2,w8,w9,w103],[w3,w72,w4,w2,w141,w9,w187],[w3,w72,w4,w2,w197,w9,w103],[w3,w72,w4,w2,w188,w9,w103],[w3,w72,w4,w2,w141,w134,w103],[w3,w72,w4,w2,w8,w119,w103],[w3,w4,w2,w8,w119,w103],[w3,w72,w4,w2,w8,w120,w103],[w3,w72,w4,w198,w2,w101,w103],[w3,w72,w4,w198,w2,w9,w103,w164],[w3,w72,w4,w206,w2,w9,w103],[w3,w72,w4,w198,w2,w134,w103],[w3,w121,w4,w2,w125,w9,w103],[w3,w72,w4,w2,w125,w9,w103,w164],[w3,w72,w2,w125,w9,w103,w129],[w3,w72,w4,w2,w162,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_7 : qh0 2 lr_T 7 lr_d_2_7_7 := jc0 (nl_not := 165) (nl_bin := 168) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 537 [14272221684057526127,12733288879695967669,5450171054787048880,5463697380686765572,2041636683074368229,1288048314046688085,13045533230099027793,16163277619248350553,6171027891856212241,1233428068842058181,5931897690340266464,2016298768678593882,2166759463626423052,2514562599570313472,2106290565046148133,17730986197878066271,17950383549322741299,12878654028902358922,15110088858957061266,16161324613159856881,1007011759222817041,11505990122047750086,9293984608733203450,18126844524119052511,4660974365368127360,18076830708447318272,1593708890904817474,12502265312591052252,1941309677658556431,18075214151040031887,818544603319729421,2166232597053742973,13424979675923336299,10318012487486782662,1953217491476921083,1093842464147484011,2162936304351510211,5428158133184335691,11334288804087045499,5412154732789686091,5530311816287205391,2504894458522271488,135422468670635455,16346937101913063696,18139580870753563571,1909346051024588762,17968448790748794881,13096944809312373227,18214190285707396559,1225133631855264791,12623118843325533051,1192345611701726802,4275837686588399421,14465861091446889978,5731934126245744648,6812586075513344572,18365607960531152559,6318849352435368984,16930074689732326789,337518301459862843]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_8 : LLN := [[w3,w72,w4,w2,w125,w9,w103,w203],[w3,w72,w4,w2,w125,w134,w103],[w3,w72,w4,w2,w161,w9,w103],[w3,w121,w72,w4,w2,w223,w103],[w3,w121,w72,w4,w2,w101,w103],[w3,w121,w72,w4,w2,w9,w164],[w3,w121,w72,w2,w9,w103,w129],[w3,w121,w72,w4,w2,w54,w103],[w3,w121,w72,w4,w2,w9,w187],[w3,w121,w72,w4,w2,w134,w9,w103],[w3,w121,w72,w4,w2,w134,w103],[w3,w72,w4,w2,w101,w103,w164],[w3,w72,w4,w2,w54,w103,w164],[w3,w121,w72,w4,w2,w9,w103],[w3,w72,w2,w134,w103,w129],[w3,w222,w72,w4,w2,w9,w103],[w3,w72,w4,w2,w119,w103],[w3,w72,w4,w2,w120,w103],[w3,w4,w2,w224,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_8 : qh0 2 lr_T 7 lr_d_2_7_8 := jc0 (nl_not := 165) (nl_bin := 168) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 545 [11936213083687227396,1288103843824233867,12708878808330586305,12618226001546462961,12804226044747047347,11866979489680924159,8867869270418145919,12818717152869938507,1953260095895714643,4853262763946933,6328090857030595857,1242435267838956319,15372222966606926080,4949947838088162295,16536042401429525472,3122450650561842673,10316639538383815724,4321713514097340986,11728252124024845087,14244652739434038047,8920597188787337970,4104280210329129909,1432220134096056821,14240915539759271937,2016222854659713874,4863661041035189243,6857957904528511968,2017525492937723381,8205531161920740123,17492230241920753151,2163022988683894618,15168650474071064593,15543842883799136726,15479354436162729911,17417688590233434070,1005380048802153641,7870310200763051510,4290585710885572475,5196577341382561645,9588445155703409435,6147890361501201787,4785388863695962,16827692910667954449,14945463369320675682,13731309206363632332,4853262773226408,12805417452443501841,13398971043479370577,14897868057938566660,15891503651741245949,16076996176805069279,11519202330681409137,14771182083638067443,16104148767225274221,16221408173327759745,1953272996315317939,14320535388197860671,16139481385352094140,17776568776141631873,4475426800994859037,6292955012323607627,5814346870706255259,375451]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_9 : LLN := [[w3,w170,w4,w2,w161,w8,w9,w103],[w3,w170,w4,w2,w8,w120,w103],[w3,w4,w2,w205,w134,w103],[w3,w4,w2,w8,w120,w103,w129],[w3,w189,w4,w2,w8,w9,w103],[w3,w4,w2,w141,w8,w120,w103],[w3,w4,w2,w8,w120,w146,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_9 : qh0 2 lr_T 7 lr_d_2_7_9 := jc0 (nl_not := 165) (nl_bin := 168) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (fx0 lr_P 206 [15178643049736638468,2166232597054394276,6587631514656164971,12732537808742976267,5277756329974887861,10416578071550234880,17298075484154362734,8573165925163806221,16212977351418059804,7765877082563540657,17298145212782006046,17077314895695514368,7713259864243429227,2162028951122176779,818188063052494097,5237505298416645387,18357322021683073280,12640297849855962008,1094071295446609146,19897788022046899,18064247821566017553,9358405198331019008,12466227717306644155,12686549839870001631,1712]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def lr_d_2_7 : LLN := (((lr_d_2_7_0 ++ lr_d_2_7_1) ++ (lr_d_2_7_2 ++ (lr_d_2_7_3 ++ lr_d_2_7_4))) ++ ((lr_d_2_7_5 ++ lr_d_2_7_6) ++ (lr_d_2_7_7 ++ (lr_d_2_7_8 ++ lr_d_2_7_9))))
set_option maxRecDepth 16384 in
theorem lr_l_2_7 : qh0 2 lr_T 7 lr_d_2_7 := (zh0 (zh0 (zh0 lr_l_2_7_0 lr_l_2_7_1) (zh0 lr_l_2_7_2 (zh0 lr_l_2_7_3 lr_l_2_7_4))) (zh0 (zh0 lr_l_2_7_5 lr_l_2_7_6) (zh0 lr_l_2_7_7 (zh0 lr_l_2_7_8 lr_l_2_7_9))))
def lr_x_2_7 := p9 lr_d_2_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_2_7 : 168 = lr_d_2_7.length := by decide +kernel
def lr_d_2_8_0 : LLN := [[w3,w4,w2,w41,w8,w9,w103],[w3,w4,w2,w8,w9,w103,w208],[w0,w4,w2,w43,w8,w9,w103],[w0,w4,w2,w8,w9,w103,w214],[w0,w3,w72,w2,w9,w103],[w0,w3,w4,w2,w8,w134,w103],[w3,w4,w216,w2,w8,w9,w103],[w3,w4,w216,w2,w9,w103],[w3,w4,w217,w2,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_0 : qh0 2 lr_T 8 lr_d_2_8_0 := jc0 (nl_not := 81) (nl_bin := 168) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 462 [2164841298514677714,12860277892004176401,4352232258969125417,876445474486763324,14311351721808046786,18643598157340521,2868275157637652497,7620696736130898974,3004642821951387503,8001816552771319538,2161924273659355831,2493623179340216081,2171615398413054514,7188556861371721591,14188454234113915964,18080442066836582,2530506286438670353,8587852184021771038,8848345067925761207,8803249156757286007,1224997791968985207,4183601216328240163,16210768663559782648,17487722806114262844,14106031455712586785,76385288029469938,7210087863530946832,7112985065301650478,7183486727226353302,7055283607143289526,3191080776872359622,8147539565012611558,3829504494608518174,12418253045788517154,6680293087332600653,15450815359496803740,8418388154802839380,880989262329224708,5578948373424255538,3155652199949973791,16149362925123673964,3617273555514716433,5904978575983583794,13150452687915368650,13030816679370749148,184851825978530]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_1 : LLN := [[w3,w4,w1,w2,w141,w8,w9,w103],[w3,w4,w1,w2,w8,w134,w103],[w18,w4,w2,w43,w8,w9,w103],[w163,w4,w2,w43,w8,w9,w103],[w3,w108,w4,w2,w8,w9,w103],[w3,w72,w4,w2,w43,w8,w9,w103],[w3,w72,w4,w2,w43,w9,w103],[w3,w170,w4,w2,w43,w8,w9,w103],[w3,w4,w2,w112,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_1 : qh0 2 lr_T 8 lr_d_2_8_1 := jc0 (nl_not := 81) (nl_bin := 168) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 516 [1432164339379340363,11262222060014388401,13209608885789569611,13023582241940654964,12907206903237751986,10377580770195797170,14513243497882000399,805746578904476011,16837998497956491753,17783508543467549361,1233430131506859110,11192046855068320247,12822650886483729371,15790504143031334693,14375295806370805211,5720131243121258096,1233425682010210590,15795026657627284019,2531928400340926387,18209477856746457891,5978183930422290256,1288048314093107743,3004673331390281585,17441080994838814498,4336441078660260370,14429318268546435135,3672348499556037574,369155608255985724,13302551897141940510,9479990275609428915,8715019794391976859,2575448417269563319,4313106135779934968,17940946789928730040,17903494846400674034,9299937763876003857,13262603409580760707,17871958649510004879,13420527994393036947,2431865193085698275,9533989087018367778,1288189962463018936,8246990391745453857,11497015998962414114,863524870739275559,4471496610728694754,1225121998161709554,11203186811544343520,16356425337138206439,15824482678917107675,12420733568092009774,15792828605396991567,15733874298654]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_2 : LLN := [[w3,w4,w2,w107,w8,w9,w103],[w3,w4,w2,w43,w141,w8,w9,w103],[w3,w4,w2,w43,w8,w134,w103],[w108,w4,w2,w43,w8,w9,w103],[w72,w4,w2,w43,w8,w9,w103],[w72,w4,w2,w43,w9,w103],[w170,w4,w2,w43,w8,w9,w103],[w4,w2,w43,w8,w9,w103,w129],[w4,w2,w112,w43,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_2 : qh0 2 lr_T 8 lr_d_2_8_2 := jc0 (nl_not := 81) (nl_bin := 168) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 500 [16650122290784154103,17338626250186127798,11468067102740390418,13046870074271189792,17658421710242685436,12424319400821214985,1004478234881997343,13411673468935367851,4469030204689375732,8410249332150475793,8787853027543342043,15915084301422709579,17351726473979843772,13668635651847703504,18140798431168066557,845710325277909010,14253822158859007502,17636290461306269547,3431662466879166770,795826514291461014,16989208162792193980,4571078605032874992,1233432347799576679,3437050406040119730,8008094422719984139,4340489223848244209,17565943895235479615,16157793921643110278,11185552920120848657,8657313858345320251,6121811410807421947,13265055895408473679,15818034375318024429,12857736452785298235,15851504717458816445,2000442374902333198,12948148013887459808,8006023529619203059,13814989709161239801,17940984374014158577,17370911648407074867,17931815346753111106,15827144035402788662,2941427850469957855,13038521586010780914,17931659766863334669,1004942573582545461,4896504471155068222,16353152017551659018,13497057363483751394,3004649378913235160,6857324767250801307,2935061962341773098,8070749602413343483,2460360836000911151,6858155241481549687,5756995805288061731,5715277177862180703,1089549358612858608,240089085]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_3 : LLN := [[w4,w2,w107,w43,w8,w9,w103],[w4,w2,w43,w141,w8,w9,w103],[w4,w2,w43,w8,w134,w103],[w3,w4,w2,w171,w8,w9,w103],[w3,w4,w2,w8,w9,w103,w218],[w18,w4,w2,w8,w9,w103,w214],[w18,w3,w4,w2,w8,w134,w103],[w3,w4,w2,w173,w8,w9,w103],[w163,w4,w2,w8,w9,w103,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_3 : qh0 2 lr_T 8 lr_d_2_8_3 := jc0 (nl_not := 81) (nl_bin := 168) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 488 [14632509681318355200,18320493141216450290,1124715889034707507,1126459236403597557,17316296539786771637,8122840042639698701,14605419778989321294,1225157183281821382,13290066773503131743,18280462572870520660,14797057185870983120,17711844094685548251,9172654854298356484,1094052600274965694,16161518080044611069,18171949746572275985,13183232347894812659,9154423415016205835,13530941419665996743,46147984703838463,3833461660673936401,15824483178137784027,12840698451405693710,18324954390615808829,15849573704904187380,11479884699570650551,18334102345542188504,15263000266190898148,16389457067789721139,11743654376912248617,3146253419986866399,17349679712327985007,13451174206779304822,3769355734719995392,2531922658296017699,13416115311853664035,898297384796647884,959090830832622956,6968922838520430864,13143415823360880239,12744956486630151778,14294963331203454572,2189539759184612862,16361891914632422131,16400791501383356659,14658289774820026355,5835743930830879263,18071308185138480399,7622822922294332321,4963193334199964,3684843137388371985,8584743948772062847,8623472100181241015,8620653604536870599,7]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_4 : LLN := [[w163,w3,w4,w2,w8,w134,w103],[w3,w72,w4,w2,w8,w9,w103,w214],[w3,w72,w4,w2,w9,w103,w214],[w3,w211,w4,w2,w8,w9,w103],[w3,w4,w2,w220,w8,w9,w103],[w3,w4,w2,w8,w134,w103,w214],[w3,w72,w2,w14,w8,w9,w103],[w3,w72,w2,w14,w9,w103],[w3,w170,w2,w14,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_4 : qh0 2 lr_T 8 lr_d_2_8_4 := jc0 (nl_not := 81) (nl_bin := 168) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 488 [6994618059908838929,7692965066161482086,1004837435876140555,7362988014356358892,16598961962391395163,4575958350442660994,4072160652398375813,15784542127356889931,17883274570005764683,11262240139813107848,12876011288701459019,1153222634570780559,16780678879718555521,15784542127365245749,17881645848557750859,4290466770692311192,9836135345415764872,3307631271891558471,12874701455662129819,12962090870849282848,7830834510126952924,1154181731438474607,2697217213539106305,3109385945064064501,17762014159388908370,13890520843472192871,13554741330795914545,7881224654625509380,7333669812270033195,11140698399762596534,7419341422116547404,2047936913586571980,12749989630340881350,3606885381957356303,13381234844352258898,2946395052350431667,17662584690989707458,302217809485360295,12840061652303933712,4268043671190053091,12804547047357091355,1154102043193586225,2531886236244619505,13446355557009269389,5552249005321881586,3612769960265911693,2862216180453903]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_5 : LLN := [[w3,w4,w2,w142,w8,w9,w103],[w3,w4,w2,w142,w9,w103],[w3,w4,w2,w225,w8,w9,w103],[w3,w4,w2,w14,w141,w8,w9,w103],[w3,w4,w2,w14,w8,w134,w103],[w3,w72,w4,w198,w2,w8,w9,w103],[w3,w72,w4,w2,w125,w8,w9,w103],[w3,w4,w2,w125,w8,w9,w103],[w3,w121,w72,w4,w2,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_5 : qh0 2 lr_T 8 lr_d_2_8_5 := jc0 (nl_not := 81) (nl_bin := 168) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 475 [16407212761711444035,12840239391265203024,12836300973101072611,13959157431758107057,12876511861330260410,17416192456395973042,2382932041479166759,16407231031732659122,13034457673044832448,3582524559827988705,15146204857458626564,2536144731335238456,15752198562180641691,10205395164170080472,17346366215666437931,5719468940295097632,15065632229215375616,2341681272040147820,3107146859268273451,881004767726414069,13886619774058953999,12752803335523347374,6815794380932190688,12819805239793749515,7600653950987930514,13747008722479717065,2162034857643886754,12935279903435347985,5470481539038231732,9816472970141418655,5441333029916166197,17987267285299743691,1288184026638451799,15272749496742693713,11480205074995393925,10330924271576265658,5828150158663607227,18131296446670641963,1233433006271628324,1581806009087421933,14694430965369391925,17094322348511469115,13383822601522977563,18198853339053144769,2012154610551827339,2162031150060648623,6031645176369612049,1005181356913833467,16509442748952261964,734216401394]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_6 : LLN := [[w3,w121,w4,w2,w8,w9,w103],[w3,w72,w4,w2,w8,w9,w103,w164],[w3,w4,w2,w8,w9,w103,w164],[w3,w72,w170,w4,w2,w8,w9,w103],[w3,w72,w2,w8,w9,w103,w129],[w3,w72,w4,w2,w8,w9,w103,w187],[w3,w72,w4,w2,w141,w9,w103],[w3,w72,w4,w2,w8,w134,w103],[w3,w72,w4,w198,w2,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_6 : qh0 2 lr_T 8 lr_d_2_8_6 := jc0 (nl_not := 81) (nl_bin := 168) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 583 [3823870548557971503,13066337478409320267,17697832341596796404,13024655528109086237,13024655659179397296,13897920558368764402,1941813727606284115,13524039144001843701,15065068592653670130,2262199839156728787,1006395817522115038,13379960665249115484,7868283381260950690,7884943901281279773,909941715702117045,21904161665448747,18077998470313140241,16005543357558283745,3145438488635826678,3029983753833740843,7880188801819024493,15114581104719935194,8570572409988227761,3511308163065772587,4049352967802928644,11584596206240806735,15136385102409305356,12876832272240287988,2016218506621673303,12830539894089786147,1154103179685470450,5702440808965283329,10343399598964482872,12808749515352533243,10025286242667710648,14463510930357691164,7562120069623431633,1233428325581687581,3187190412424909280,795759562939139019,11726440130496098997,2027378232252840747,12447715524948976563,13813297388944356021,77089235183304946,5428167727128056094,5448312784824783167,3590306515302072149,13528579461542261237,2500835758625991506,6031759222624088861,17489021127318527407,17429175865819772363,2162028951180880856,6853236647662675473,7498488818158715639,12464709206987709227,18063703875313727503,13156729720079592378,17733797771530997663,18098589467602320345,15705979334315538171,9299934404648493128,13022216496815966264,10281519857308128444,9836908725653260300,14685037206988949755,10809086036940]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_7 : LLN := [[w3,w72,w4,w2,w125,w9,w103],[w3,w121,w72,w4,w2,w9,w103],[w3,w72,w4,w2,w9,w103,w164],[w3,w72,w170,w4,w2,w9,w103],[w3,w72,w2,w9,w103,w129],[w3,w72,w4,w2,w9,w103,w187],[w3,w72,w4,w2,w134,w103],[w3,w4,w2,w195,w8,w9,w103],[w3,w121,w170,w4,w2,w8,w9,w103],[w3,w170,w2,w8,w9,w103,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_7 : qh0 2 lr_T 8 lr_d_2_8_7 := jc0 (nl_not := 81) (nl_bin := 168) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 559 [1155394035974686031,17560589173138377553,1953309565202152197,933668007114951661,12804265563914482127,18094124353112168369,12878271038818164251,77652211174996721,2447623614207578384,17723000850885162315,17518997438643549515,17518809926910810891,13510653002251184923,14929984010677891767,8205531161906064218,1224997919267353279,11731349173492989245,2264714648536481311,7850283694861197230,7866429495476084589,11586122068791571130,12020531677042127554,3169174732783893357,1153224833503045647,17472597834614908849,14389706556245746598,12878741465895856048,8870877094548583351,12830559054919269170,1153220589923478439,2532032282969460529,2375849530831188530,3209695412054312367,5702463898111243043,14640109542760898632,11727850277942471724,17487725515010253612,16407381211366996524,3038701362790642096,12804211691888030508,16159600575174996671,10885082306151710993,3141278314895593243,2160830074184511259,9293735390732823543,2011129981144201515,1233425413830491947,16103239187109567019,1006766582305519808,11216455290559540078,976451720734976811,8655340941920275853,17994759082896175306,3110758869674978829,3535853547122070522,9808260383906723314,3121574317154099423,3133145431495848634,17706512206704729899,1215709244977841258,3617018661809934839,15742044550713102882,3655248482762019264,8570969810724679474,2308651]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_8 : LLN := [[w3,w170,w4,w2,w8,w9,w187],[w3,w170,w4,w2,w141,w8,w9,w103],[w3,w170,w4,w2,w8,w134,w103],[w3,w4,w2,w205,w8,w9,w103],[w3,w4,w2,w205,w9,w103],[w3,w4,w2,w8,w134,w103,w129],[w3,w196,w4,w2,w8,w9,w103],[w3,w4,w2,w141,w8,w9,w187],[w3,w4,w2,w197,w8,w9,w103],[w3,w4,w2,w8,w134,w103,w187]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_8 : qh0 2 lr_T 8 lr_d_2_8_8 := jc0 (nl_not := 81) (nl_bin := 168) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 563 [3103294608178695215,15933134656733291194,17490462585713516767,11723636026669971994,10163935021743385131,3110758852327432077,6995181010359165946,1005757556850446155,15055745529470305100,14029472722635111215,16203717306014093521,1288102470754677971,3429943884867771905,12218495447699375094,6587282969411062619,10788669962700503724,16094557874980362539,4204986954492000641,6855923465191493636,5931858850123031386,6464111473964950028,14204622420883592477,5958755734518606929,1092998246870340111,1233424516247769554,3617008641941381922,17640830435220140556,17487992826719046944,2162026907977436960,7271544223488735505,68313659183584233,18123012236857315100,13964414359612135936,10733930381110256081,8805294911794519556,18289643485148535339,3138351092386721293,11790629073075350703,12262073298935483803,11590252032540332730,12031976820886853535,15360614020201648132,15794039225510026460,14696683861112082893,6464103814172192748,6828895595144793429,10804630128171879660,13063778210242695172,5454691158883261652,17663624267072621533,13050353867931249883,2043751141750459737,14239005486080969413,5607476158186384478,16193303917824577792,6603885018395624128,8284981928370355366,3413178324378856362,29868626925698759]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_9 : LLN := [[w3,w4,w2,w8,w226,w103,w187],[w3,w121,w4,w2,w141,w8,w9,w103],[w3,w4,w2,w8,w188,w9,w103],[w3,w4,w2,w141,w8,w134,w103],[w3,w4,w2,w8,w120,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_9 : qh0 2 lr_T 8 lr_d_2_8_9 := jc0 (nl_not := 81) (nl_bin := 168) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (fx0 lr_P 255 [11727902423632577757,6586223290273762827,3110592111325337018,12878654094296380154,15400654156393018848,1233428068350815393,17430420762515280864,16509160310030675890,1154104534871912947,16125435269783556097,8197499950398788784,12636208971228838703,18099722589661257421,6691457741054811570,17032268111829867725,3430366380391779013,4467869918786863579,2046523154211452433,17013585835992704700,15635828929836571435,12735829902959490486,2158841386746429909,818437264632442072,303708885961274971,821624422435651856,18361016904181972747,17357073551893884786,2161111489015877434,17037948486840082328,965273813471]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def lr_d_2_8 : LLN := (((lr_d_2_8_0 ++ lr_d_2_8_1) ++ (lr_d_2_8_2 ++ (lr_d_2_8_3 ++ lr_d_2_8_4))) ++ ((lr_d_2_8_5 ++ lr_d_2_8_6) ++ (lr_d_2_8_7 ++ (lr_d_2_8_8 ++ lr_d_2_8_9))))
set_option maxRecDepth 16384 in
theorem lr_l_2_8 : qh0 2 lr_T 8 lr_d_2_8 := (zh0 (zh0 (zh0 lr_l_2_8_0 lr_l_2_8_1) (zh0 lr_l_2_8_2 (zh0 lr_l_2_8_3 lr_l_2_8_4))) (zh0 (zh0 lr_l_2_8_5 lr_l_2_8_6) (zh0 lr_l_2_8_7 (zh0 lr_l_2_8_8 lr_l_2_8_9))))
def lr_x_2_8 := p9 lr_d_2_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_2_8 : 88 = lr_d_2_8.length := by decide +kernel
def lr_d_2_9_0 : LLN := [[w0,w3,w4,w2,w8,w9,w103],[w3,w4,w1,w2,w8,w9,w103],[w3,w4,w2,w43,w8,w9,w103],[w4,w2,w43,w8,w9,w103],[w18,w3,w4,w2,w8,w9,w103],[w163,w3,w4,w2,w8,w9,w103],[w3,w4,w2,w8,w9,w103,w214],[w3,w4,w2,w14,w8,w9,w103],[w3,w72,w4,w2,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_9_0 : qh0 2 lr_T 9 lr_d_2_9_0 := jc0 (nl_not := 18) (nl_bin := 88) (next_not := lr_d_1_9) (next_bin := lr_d_2_8) (nx_not := lr_x_1_9) (nx_bin := lr_x_2_8) (fx0 lr_P 529 [12903127397306454784,3509056385091632425,3977821358401326883,2742582441546938167,3102408669543736099,16098616720046160431,8071702536137012144,2194228358861101327,8228694664378785395,14342975320908490651,14671825398060747642,2446816629446807373,1154064399012424860,8593139741913386865,17806682586441256603,2267300692569585489,11181346107158139380,12734702761837459278,15808180808830361456,315517024949579531,17379249260777378078,11183267108577074050,828151105966059342,3225901579841291,3328461253659070707,17524362922036687771,8290578193114690451,13971023872606748531,15993683259119956160,1269246522078207500,3328461253659123955,12946776643729683355,17831781950897207088,3430987509976720226,13897943276844830970,1288048186327110910,8808810497940655985,14002806555057467182,13388277510764112678,11201222715238977020,14399687633470778487,13235088400781145792,2164841298514674736,802610717921059345,2663174611924624139,3697062906650734770,12734702761756848495,3099585610271715120,1233427754326507275,12942279996569883104,12901700436048691699,17748498087929077553,17343573000101538944,9165865858671005573,4557149260305457349,1004781763609997505,1012325787957672956,122265147292041791]) lr_cfg (fun _ => lr_l_1_9) (fun _ => lr_l_2_8) lr_n_1_9 lr_n_2_8 rfl rfl (by decide +kernel)
def lr_d_2_9_1 : LLN := [[w3,w72,w4,w2,w9,w103],[w3,w170,w4,w2,w8,w9,w103],[w3,w4,w2,w8,w9,w103,w129],[w3,w4,w2,w8,w9,w103,w187],[w3,w4,w2,w141,w8,w9,w103],[w3,w4,w2,w8,w134,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_9_1 : qh0 2 lr_T 9 lr_d_2_9_1 := jc0 (nl_not := 18) (nl_bin := 88) (next_not := lr_d_1_9) (next_bin := lr_d_2_8) (nx_not := lr_x_1_9) (nx_bin := lr_x_2_8) (fx0 lr_P 335 [8012202808849744415,12935174992294186809,17417688691273711409,2662537320043904013,1962430288524064783,11887267945136505055,1233424524234919707,17519842711358090035,13382677959525219341,16072268951477794034,17307114362011042000,15303006348924633059,2093595550405103096,17442174235548003213,4840144678254750531,3616125729229508864,2554159065167246066,5040427602380144435,3652650260956519693,8012662214660928155,5549826787269898036,1154137498745322179,15053759757802348033,3115878229902143965,12732436389123701175,3655919228726604464,15183146297093480091,12735457414513129457,4692481481515727552,14781370059664134400,868193981860869663,9152436845979316124,16072260687151068414,15689645911383929552,1007451499397941233,12406587895989521741,10316917658179648303,1288048186268562167,17825057043972559089,13204295699850436420,14613511896676946928,12442559498291226106,17838666507378277215,217]) lr_cfg (fun _ => lr_l_1_9) (fun _ => lr_l_2_8) lr_n_1_9 lr_n_2_8 rfl rfl (by decide +kernel)
def lr_d_2_9 : LLN := (lr_d_2_9_0 ++ lr_d_2_9_1)
theorem lr_l_2_9 : qh0 2 lr_T 9 lr_d_2_9 := (zh0 lr_l_2_9_0 lr_l_2_9_1)
def lr_x_1_10 := p9 lr_d_1_10
theorem lr_n_1_10 : 1 = lr_d_1_10.length := rfl
def lr_x_2_9 := p9 lr_d_2_9
theorem lr_n_2_9 : 15 = lr_d_2_9.length := rfl
def lr_d_2_10 : LLN := [[w3,w4,w2,w8,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_10 : qh0 2 lr_T 10 lr_d_2_10 := jc0 (nl_not := 1) (nl_bin := 15) (next_not := lr_d_1_10) (next_bin := lr_d_2_9) (nx_not := lr_x_1_10) (nx_bin := lr_x_2_9) (fx0 lr_P 44 [1152095900241233149,12397390501358139833,143006450337255179,13767346765122552351,2277516351020576969,12979281818945637061,0]) lr_cfg (fun _ => lr_l_1_10) (fun _ => lr_l_2_9) lr_n_1_10 lr_n_2_9 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_root : dx0 2 (W lr_T) 10 theInputs.toFinset := yc0 lr_l_2_10 (by decide +kernel)

def T_raw : Nat := 14411742072888164621
def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [13]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := dc0 wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact dp0 (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 3) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) lr_root h hlt

end PEqualNP.Outside.V_meta_132979__k13

theorem PEqualNP.Outside.V_meta_132979__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411742072888164621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411742072888164621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132979__k13.upper, PEqualNP.Outside.V_meta_132979__k13.lower⟩
