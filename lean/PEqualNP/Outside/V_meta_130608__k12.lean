import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130608__k12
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
private lemma r7 {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact f3))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem r8 {u R T E K W'} (hB : f6 T R E = true) (hI : r5 u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply f9 hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [f5, List.map_map, Function.comp_def] using this
def r9 {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem d0 {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (r9 rows) = kept k (r9 rows a) (ws.map (r9 rows)) := by cases k <;> rfl
theorem d1 {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    r9 rows (comb d a b) = comb d (r9 rows a) (r9 rows b) := by unfold comb; split_ifs <;> rfl
theorem d2 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (r9 rows goal) s (ws.map (r9 rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, d0, d1] at ih ⊢; exact Run.two op hd ka kb ih
theorem d3 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬v9 (r9 rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : j1 u bank (ws.map (r9 rows)))
    (hl : ∀ q bs, Reach u roots q bs → j0 u bs (r9 rows goal) → L ≤ q) :
    L + mass (ws.map (r9 rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := y3 nc (d2 rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev d4 := Nat × Nat × List Nat × Bool
def d5 (u : Bool) (R : List Nat) (T : Nat) (s : d4) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ f5 R, j0 u (roots.map observe) (r9 f (observe a))) ∧
    ¬v9 (r9 f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → j0 u bank (r9 f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def d6 : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && d6 xs
theorem d7 {l : List Nat} (h : d6 l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [d6, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def d8 : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => d8 vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem d9 (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem qq0 (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    d8 vs w r < 64 := by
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
theorem kq0 (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (d8 vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [d8, ih _ _ hni, f0, d9, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem zq0 (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (d8 vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [d8, List.getElem_cons_zero]
      rw [kq0 vs _ _ v hv_not, f0, d9, hw v (List.mem_cons_self ..), g7, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [d8, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [f0, d9, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def vq0 (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  d6 vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := d8 vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem jq0 {u R T E R' E' G d L vs w flip} (_hB : f6 T R E = true) (hB' : f6 G R' E' = true)
    (hL : LowN u R' G L) (h : vq0 u R T R' G d vs w flip = true) : d5 u R T (d, L, vs, flip) := by
  have b' := f8 hB'
  simp only [vq0, g6, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := d7 hnd
  let f : Row → Row := fun r => ⟨d8 vs w r.val, qq0 vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ f5 R, j0 u ((f5 R').map observe) (r9 f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : r9 f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, c6 ⟨vs[j], hi6⟩ (f r), c6 ⟨j, hj6⟩ r]
        exact zq0 vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : r9 f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, c6 ⟨i, hi6⟩ (f r)]
        exact kq0 vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, f5 R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : r9 f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact g4 b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : r9 f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => g4 b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact j4 hc)
  · cases flip
    · have obs : r9 f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : r9 f (observe (W T)) = inv (observe (W G)) := by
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
def yq0 (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => yq0 u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def xq0 (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := r9 f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, j0 u bank (RF f v)
theorem bq0 (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem gq0 {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [bq0, bq0]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem fq0 {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [bq0]; exact Nat.zero_testBit _
theorem cq0 {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem pq0 {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [bq0, bq0]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem mq0 {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : v9 (RF f v) := by
      rw [← gq0 dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, fq0]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, cq0 dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem rq0 {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : j0 u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← gq0 dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, fq0]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, cq0 dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, pq0 dom] at e
    have e' := j6 hu e; rwa [inv_inv'] at e'
theorem dq0 {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : j0 u bank (RF f a)) (hb : j0 u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ j0 u next (RF f (nb o a b)) ∧ ∀ v, j0 u bank v → j0 u next v := by
  obtain ⟨e, he, heq⟩ := f2 u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, y7, d1]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := y1 (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => j9 _ (hP v hv), ?_, fun v hv => j9 _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem qk0 {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : j0 u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, fq0⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem kk0 {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (yq0 u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => j9 _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := dq0 c.1 _ _ ho hr hP (qk0 hP c.2.1) (qk0 hP c.2.2)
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
def zk0 (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then zk0 u d P vs (Nat.add acc 1)
    else if avD u d P m then zk0 u d P vs acc
    else none
def vk0 (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def jk0 (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match zk0 u c.1 c.2.2.2 rest 0 with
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
theorem yk0 {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    j0 u bank (RF f v) :=
  rq0 dom hP (by simpa only [av, avD] using h)
theorem xk0 {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), zk0 u d P l acc = some s0 →
      (∀ v ∈ l, j0 u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [zk0, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold zk0 at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := xk0 dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact yk0 dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := xk0 dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact yk0 dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem hk0 {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, j2]; exact Nat.add_le_add (mq0 dom v) ih
theorem bk0 {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    vk0 d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [vk0, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (mq0 dom a) _
theorem gk0 (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (r9 f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬v9 (r9 f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → j0 u bank (r9 f (observe (W T))) → c.2.1 ≤ p
theorem fk0 {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : jk0 u k rest a b (nb o a b) ka kb c = true) :
    g1 u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold jk0 at h
  cases hr0 : zk0 u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := xk0 dom hP rest 0 s0 hr0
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
        (sumc c.1 rest + cn c.1 (nb o a b)) + (vk0 c.1 ka a + vk0 c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = vk0 c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = vk0 c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ j0 u bank' (RF f (nb o a b)) ∧
        (∀ v, j0 u bank v → j0 u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (vk0 c.1 ka a + vk0 c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := dq0 o a b ho hr hP (yk0 dom hP ha') (yk0 dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, yk0 dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : j1 u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (r9 f)) := by
      rw [gk0]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), j0 u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact yk0 dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact yk0 dom r2 (hka rfl)
        · exact kb' v hv
    have bound := d3 f (x2 run _ nd rfl) nc r1 supp lo
    rw [gk0, j2] at bound
    have m1 := bk0 dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := bk0 dom kb b (rest.map (RF f))
    have m3 := hk0 dom rest
    have m4 := mq0 dom (nb o a b)
    omega
def ck0 (u : Bool) (Z : List d4) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, yq0 u (xq0 s.1 s.2.2.1) c.2)
theorem pk0 {u R T} {Z : List d4} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, d5 u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ck0 u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (xq0 (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [gq0 dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := kk0 q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ck0, Nat.zero_add] using b1, b2, lo⟩
theorem zNil {α : Type} {P : α → Prop} : ∀ s ∈ ([] : List α), P s := fun _ h => by cases h
theorem mk0 {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ s ∈ l, P s) :
    ∀ s ∈ a :: l, P s := fun s h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ ha) (hl s)
def rk0 (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (d8 vs 0 r) src then Nat.lor (d8 vs 0 r) (Nat.pow 2 dst) else d8 vs 0 r
theorem dk0 (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rk0 vs src dst r < 64 := by
  have hq : d8 vs 0 r < 2 ^ 6 := qq0 vs 0 r (by decide) hv
  unfold rk0
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem qz0 (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rk0 vs src dst r).testBit i = (d8 vs 0 r).testBit i := by
  unfold rk0
  split_ifs
  · rw [f0]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := d9 dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem kz0 (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rk0 vs src dst r).testBit dst = (d8 vs 0 r).testBit src := by
  have h0 : (d8 vs 0 r).testBit dst = false := by
    rw [kq0 vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rk0
  rw [g6]
  cases hb : (d8 vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, f0]
    change ((d8 vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def zz0 (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  d6 vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rk0 vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem vz0 {u R T E R' E' G d L vs src dst flip} (_hB : f6 T R E = true) (hB' : f6 G R' E' = true)
    (hL : LowN u R' G L) (h : zz0 u R T R' G d vs src dst flip = true) : d5 u R T (d, L, vs, flip) := by
  have b' := f8 hB'
  simp only [zz0, g6, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := d7 hnd
  let f : Row → Row := fun r => ⟨rk0 vs src dst r.val, dk0 vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ f5 R, j0 u ((f5 R').map observe) (r9 f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : r9 f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, c6 ⟨vs[j], hi6⟩ (f r), c6 ⟨j, hj6⟩ r]
        change (rk0 vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [qz0 vs src dst r.val vs[j] hneq]
        exact zq0 vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : r9 f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, c6 ⟨i, hi6⟩ (f r), c6 ⟨js, hjs6⟩ r]
        change (rk0 vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, kz0 vs src dst r.val hndst, ← hs_eq]
        exact zq0 vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, f5 R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
  · cases flip
    · have obs : r9 f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact g4 b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : r9 f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => g4 b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact j4 hc)
  · cases flip
    · have obs : r9 f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : r9 f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := j6 hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def jz0 (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (jz0 f a) = bit (f r) a := bit_table _ _
theorem yz0 (f : Row → Row) (d : Nat) (a b : Sig) : jz0 f (bin d a b) = bin d (jz0 f a) (jz0 f b) := by
  apply q5; intro r; simp only [bit_rename, bit_bin]
theorem xz0 (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (jz0 f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem bz0 (f : Row → Row) : jz0 f zero = zero ∧ jz0 f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem gz0 {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (jz0 f T) k (S.image (jz0 f)) := by
  have inj := xz0 f onto
  obtain ⟨fz, fo⟩ := bz0 f
  have pp (v) (p : proper v) : proper (jz0 f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : jz0 f (bin d a b) ∉ (insert a (insert b U)).image (jz0 f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, yz0] at fresh ih ⊢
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
def fz0 (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def cz0 (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), cz0 i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold cz0; decide +kernel
theorem pz0 (i : Nat) (hi : i < 5) (v : Nat) : W (fz0 i v) = jz0 (sig i) (W v) := by
  apply q5; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (fz0 i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold fz0; rw [f0, f0, s1, s2, g9, g9, g9]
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
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => fz0 i v) v
theorem mz0 : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (fz0 i a) = W (fz0 i b) := mz0 l hl' h
    rw [pz0 i hi a, pz0 i hi b] at e
    apply q5; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def rz0 (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem dz0 {u T k} (l : List Nat) (hT : rz0 T l = true) (s : List Nat)
    (h : g1 u (W T) k ((s.map (permN l)).map W).toFinset) : g1 u (W T) k (s.map W).toFinset := by
  simp only [rz0, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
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
      have hs' : g1 u (W (fz0 i T)) k ((s.map (fz0 i)).map W).toFinset := by
        apply ih hl' (fz0 i T) (s.map (fz0 i))
        have e1 : (s.map (fz0 i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (fz0 i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := gz0 run (sig i) onto
      rw [← pz0 i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (fz0 i)).map W).toFinset = (s.map W).toFinset.image (jz0 (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, pz0 i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def qv0 (_ : KwD) : KwM := (0, 0, 0, 0, 0, 0, 0, 0, false)
def kwOK (_ : Nat) (_ : KwD) : Bool := false
def kv0 (_ : List Nat) (_ : KwM) : Bool := false
theorem zv0 {T k : Nat} {l : List Nat} (_ : (l.map W).Nodup) (_ : l.length = k + 1)
    (_ : ∀ x ∈ l, x < 2 ^ 64) (q : KwD) (hT : kwOK T q = true) (_ : kv0 l (qv0 q) = true) :
    g1 false (W T) k (l.map W).toFinset := Bool.noConfusion hT
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem vv0 (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
theorem jv0 (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := vv0 (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem yv0 {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem xv0 (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := jv0 b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem bv0 {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem gv0 {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [g9, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem fv0 {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← gv0 hv]
  rw [xv0, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem cv0 {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def pv0 (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (pv0 N m) (Nat.pow 2 N))
theorem mv0 (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (pv0 N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [pv0, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mv0 N m x hx
    change x * (1 + pv0 N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (pv0 N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * pv0 N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + pv0 N m * x * 2 ^ N < 2 ^ N + pv0 N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = pv0 N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * pv0 N m + 1) * 2 ^ N := by rw [Nat.mul_comm (pv0 N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem rv0 (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (pv0 N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (pv0 N (m + 1)) = 2 ^ N * Nat.mul x (pv0 N m) + x := by
      change x * (1 + pv0 N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (pv0 N m)]
      rw [Nat.mul_comm (pv0 N m) x, Nat.mul_comm (x * pv0 N m) (2 ^ N)]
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
      exact rv0 N m x hx i' j (by omega) hj
def dv0 (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif g8 w m then blkM else 0) (Nat.mul (dv0 blkM pow2N w ms) pow2N)
theorem qj0 (N w : Nat) : ∀ P : List Nat,
    dv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, dv0, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := qj0 N w ps
    simp only [List.map_cons, dv0, List.length_cons, Nat.succ_mul, f1]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change dv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem kj0 (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (dv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, dv0, f0, f1]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (dv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (dv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show dv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          dv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (dv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show dv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        dv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact kj0 N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def zj0 (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif g8 w m then 1 else 0) (Nat.mul (zj0 w ms) 2)
theorem vj0 (w : Nat) : ∀ Q : List Nat, zj0 w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, zj0, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := vj0 w qs
    simp only [List.map_cons, zj0, List.length_cons, Nat.pow_succ, f1]
    change ((bif w.testBit q then 1 else 0) ||| (zj0 w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem jj0 (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (zj0 w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, zj0, f0, f1]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (zj0 w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (zj0 w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show zj0 w (qs.map (Nat.pow 2)) * 2 = zj0 w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
      change (zj0 w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show zj0 w (qs.map (Nat.pow 2)) * 2 = zj0 w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact jj0 w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem yj0 {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    g1 uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := cv0 hlt hne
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
def xj0 (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match m6 cuts i with
    | some c => jk0 u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match m6 kwms (Nat.sub i n0) with
      | some q => kv0 (p4 rest a b z ka kb) q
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
def hj0 : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match hj0 ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def bj0 (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if xj0 u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def gj0 (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match bj0 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match bj0 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match bj0 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  bj0 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def fj0 (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else gj0 true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else gj0 true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else gj0 true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else gj0 true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else gj0 false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else gj0 false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match fj0 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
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
  let uw := dv0 blkM pow2N w PM
  let vw := Nat.mul (zj0 w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (hj0 winfo) 0 hs
def cj0 (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => cj0 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev pj0 (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (rz0 T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def mj0 (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (rz0 T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem rj0 {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : mj0 T t = true) : pj0 u R T t := by
  simp only [mj0, g6, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem dj0 {u R T t k next o rest a b ja jb i} (ht : pj0 u R T t)
    (hn : ∀ s ∈ next, g1 u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ p4 rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : xj0 u k t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map qv0)) t.perms (p9 next) rest a b (nb o a b) ja jb i = true) :
    g1 u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold xj0 at hi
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
            simp only [rz0, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← p5]
          apply dz0 l hsym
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
                exact hd.1 ⟨y, hy, mz0 l hlt5 he⟩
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
        cases hg : m6 (p9 (t.kws.map qv0)) (Nat.sub i t.cuts.length) with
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
          exact zv0 (p7 nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : m6 (p9 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact fk0 (ht.1 q (m7 hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def qy0 (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem ky0 (u : Bool) (P Q : List Nat) : qy0 u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem zy0 {u P Q m1 m2 l1 l2} (h1 : qy0 u P Q m1 l1) (h2 : qy0 u P Q m2 l2) :
    qy0 u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [f0, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem vy0 {u P Q x} (hx : WInv u P Q x) : qy0 u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem jy0 (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (zj0 w (Q.map (Nat.pow 2))) (pv0 Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, dv0 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (dv0 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (dv0 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := dv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (zj0 w (Q.map (Nat.pow 2))) (pv0 N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := qj0 N w P
  have hvw : vw < 2 ^ (M * N) := mv0 N M (zj0 w (Q.map (Nat.pow 2))) (vj0 w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact bv0
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := kj0 N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [rv0 N M (zj0 w (Q.map (Nat.pow 2))) (vj0 w Q) i j hi hj, jj0 w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, fv0 hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, g9, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem yy0 (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    qy0 u P Q ((hj0 ws).headD 0) (ws.map Prod.fst)
  | [], _ => ky0 u P Q
  | x :: xs, hxs => by
    have ih := yy0 u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := vy0 (hxs x (List.mem_cons_self ..))
    unfold hj0
    cases hs : hj0 xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [f0, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact zy0 hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using zy0 hx ih
theorem xy0 {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    qy0 u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem hy0 {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    qy0 u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ bv0
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [g9, fv0 hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem by0 (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem gy0 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : pj0 u R T0 t) (hn : ∀ sx ∈ next, g1 u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ p4 (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : qy0 u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : bj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map qv0)) t.perms (p9 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    g1 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold bj0 at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : xj0 u k t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map qv0)) t.perms (p9 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact dj0 ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact yj0 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem fy0 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : pj0 u R T0 t) (hn : ∀ sx ∈ next, g1 u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : qy0 u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : qy0 u t.mts t.xts kaM [a]) (hkb : qy0 u t.mts t.xts kbM [b])
    (hkz : qy0 u t.mts t.xts kz [nb o a b])
    (hchk : gj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map qv0)) t.perms (p9 next)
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
  unfold gj0 at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := p9 t.cuts
  set kwms := p9 (t.kws.map qv0)
  set nx := p9 next
  set m0 := Nat.lor kRest kz
  cases h1 : bj0 u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : bj0 u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : bj0 u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact gy0 ht hn opk nk sub rlen_eq hfit (zy0 hkR hkz) (by0 (prefWs ++ bsWs) a b z false false) hchk
        · exact gy0 ht hn opk nk sub rlen_eq hfit (by have h := zy0 (zy0 hkR hkz) hkb; rwa [List.append_assoc] at h) (by0 (prefWs ++ bsWs) a b z false true) h3
        · exact gy0 ht hn opk nk sub rlen_eq hfit (by have h := zy0 (zy0 hkR hkz) hka; rwa [List.append_assoc] at h) (by0 (prefWs ++ bsWs) a b z true false) h2
        · exact gy0 ht hn opk nk sub rlen_eq hfit (by have h := zy0 (zy0 hkR hkz) (zy0 hka hkb); rwa [List.append_assoc] at h) (by0 (prefWs ++ bsWs) a b z true true) h1
theorem cy0 {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : pj0 u R T t) (hn : ∀ sx ∈ next, g1 u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : qy0 u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : fj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map qv0)) t.perms (p9 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    g1 u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    fy0 ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (vy0 ha) (vy0 hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold fj0 at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else gj0 false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map qv0)) t.perms (p9 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := r7 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := xy0 (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [g9, g9, f0, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [g9, g9]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := r7 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := xy0 (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [g9, f0, g9, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [f0, f0]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else gj0 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map qv0)) t.perms (p9 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else gj0 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map qv0)) t.perms (p9 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else gj0 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map qv0)) t.perms (p9 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := r7 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := hy0 (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [g9, g9]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := r7 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := hy0 (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [f0, f0]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := r7 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := hy0 (u := true) (z := nb 2 a b) (@yv0 ua ub _ ha.1) (@yv0 va vb _ ha.2.1) (fun i j hi hj => by
              rw [xv0, xv0, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, g9, tb_xor, g9]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := r7 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := hy0 (u := true) (z := nb 3 a b) (@yv0 ub ua _ hb.1) (@yv0 vb va _ hb.2.1) (fun i j hi hj => by
              rw [xv0, xv0, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, g9, tb_xor, g9]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem py0 {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → qy0 u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (hj0 ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      qy0 u P Q kRest (pW ++ bW) ∧
      fj0 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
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
      have hsuf := yy0 u P Q tl htl
      unfold goBK at hgo
      cases hst : hj0 tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), hj0 l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold hj0; cases hj0 tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : hj0 (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold hj0; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : qy0 u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := zy0 hkP hsf_cov
        cases hpk_eq : fj0 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : qy0 u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := zy0 (vy0 hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (hj0 tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem my0 {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → qy0 u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (hj0 ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        qy0 u P Q kRest (pW ++ bW) ∧
        fj0 u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        qy0 u P Q kRest (pW ++ bW) ∧
        fj0 u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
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
      cases hst : hj0 tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), hj0 l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold hj0; cases hj0 tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : hj0 (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold hj0; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (hj0 tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := py0 tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := py0 tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : qy0 u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := zy0 (vy0 hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (hj0 tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem ry0 {u R T E t k next s hs hs_out} (hB : f6 T R E = true) (ht : pj0 u R T t)
    (hn : ∀ sx ∈ next, g1 u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (pv0 t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (p9 t.cuts) (p9 (t.kws.map qv0)) t.perms (p9 next) s hs = some hs_out) :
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
      (pv0 t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact jy0 u t.mts t.xts (lt w hw)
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map qv0)) t.perms (p9 next)
        s [] winfo s (hj0 winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := my0 winfo s [] 0 hs hs_out hfst.symm hwinfo (ky0 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        qy0 u t.mts t.xts kRest (pW ++ bW) →
        fj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (p9 t.cuts) (p9 (t.kws.map qv0)) t.perms (p9 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        g1 u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact cy0 ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
theorem dy0 {u R T E t k next} (hB : f6 T R E = true) (ht : pj0 u R T t)
    (hn : ∀ sx ∈ next, g1 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    cj0 u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (pv0 t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (p9 t.cuts) (p9 (t.kws.map qv0)) t.perms (p9 next) Ws hs = true →
    r5 u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold cj0 at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (pv0 t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (p9 t.cuts) (p9 (t.kws.map qv0)) t.perms (p9 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact ry0 hB ht hn h1
      · exact dy0 hB ht hn ss hs' hl st hst
def qx0 (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (pv0 t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def kx0 (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  f6 T R E = true ∧ pj0 u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = pv0 t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = p9 t.cuts ∧ kwms = p9 (t.kws.map qv0)
theorem zx0 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : f6 T R E = true) (ht : pj0 u R T t)
    (hc : qx0 t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    kx0 u R T E t n0 n1 blkM M N pow2N repM allM PM QM (p9 t.cuts) (p9 (t.kws.map qv0)) := by
  simp only [qx0, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem vx0 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : f6 T R E = true)
    (hc : ∀ c ∈ t.cuts, CutP u R T c)
    (h : (mj0 T t && qx0 t n0 n1 blkM M N pow2N repM allM PM QM) = true) :
    kx0 u R T E t n0 n1 blkM M N pow2N repM allM PM QM (p9 t.cuts) (p9 (t.kws.map qv0)) := by
  rw [Bool.and_eq_true] at h
  exact zx0 hB (rj0 hc h.1) h.2
theorem jx0 {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : kx0 u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : r5 u T k next) (hnl : nl = next.length) (hnx : nx = p9 next)
    (h : cj0 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    r5 u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact dy0 hB ht hI Wpart hs h
def yx0 (cs : List (List Nat)) (i : Nat) : Nat :=
  match m6 cs i with | some v => v | none => 0
def xx0 : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: xx0 ws
def hx0 (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => hx0 v n (v :: acc)
def bx0 (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := yx0 pal b
      bx0 pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := yx0 pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        bx0 pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            bx0 pal prev n rest2 (hx0 prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else bx0 pal prev n rest (hx0 prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := yx0 pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            bx0 pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            bx0 pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            bx0 pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            bx0 pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def gx0 (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  bx0 pal 0 tokens (xx0 ws) []
theorem fx0 : full < 2 ^ 64 := by decide
theorem full_tb (r : Row) : full.testBit r.val = true := by
  have := r.isLt; revert r; decide +kernel
theorem cx0 (a : Nat) : W (Nat.xor a full) = neg (W a) := by
  apply q5; intro r; rw [bit_neg, bit_W, bit_W, tb_xor, full_tb r]
  cases a.testBit r.val <;> rfl
def px0 (prev : Nat → Finset Sig → Prop) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => (S = {target} ∧ proper target) ∨
      ∃ (U : Finset Sig) (a : Sig), S = insert a U ∧ proper a ∧ neg a ∉ S ∧ prev 0 (insert (neg a) U)
  | k + 1, S => (S = {target} ∧ proper target) ∨
      (∃ (U : Finset Sig) (a : Sig), S = insert a U ∧ proper a ∧ neg a ∉ S ∧ prev (k + 1) (insert (neg a) U)) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ S = insert a (insert b U) ∧
        proper a ∧ proper b ∧ a ≠ b ∧ bin d a b ∉ S ∧ px0 prev target k (insert (bin d a b) U))
def mx0 : Nat → Sig → Nat → Finset Sig → Prop
  | 0, target, k, S => ∃ k', k' ≤ k ∧ Live false target k' S
  | r + 1, target, k, S => px0 (mx0 r target) target k S
def rx0 (r : Nat) (T : Sig) (k : Nat) (S : Finset Sig) : Prop := ¬mx0 r T k S
def dx0 (r T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, rx0 r (W T) k (s.map W).toFinset
theorem qh0 (r T k) : dx0 r T k [] := fun _ h => by cases h
theorem kh0 {r T k D1 D2} (h1 : dx0 r T k D1) (h2 : dx0 r T k D2) : dx0 r T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma zh0 {p1 p2 : Nat → Finset Sig → Prop} {target : Sig}
    (hp : ∀ k S, p1 k S → p2 k S) : ∀ {k S}, px0 p1 target k S → px0 p2 target k S
  | 0, S, h => by
    rcases h with h | ⟨U, a, rfl, ha, hf, hn⟩
    · exact Or.inl h
    · exact Or.inr ⟨U, a, rfl, ha, hf, hp _ _ hn⟩
  | k + 1, S, h => by
    rcases h with h | ⟨U, a, rfl, ha, hf, hn⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, ht⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, rfl, ha, hf, hp _ _ hn⟩)
    · exact Or.inr (Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, zh0 hp ht⟩)
private lemma vh0 {prev : Nat → Finset Sig → Prop} {target : Sig}
    (hp : ∀ k S, prev k S → ∀ v ∈ S, proper v) : ∀ {k S}, px0 prev target k S → ∀ v ∈ S, proper v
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
        · exact vh0 hp ht v (Finset.mem_insert_of_mem hv)
theorem jh0 {r target k S} (h : mx0 r target k S) : ∀ v ∈ S, proper v := by
  induction r generalizing k S with
  | zero => obtain ⟨_, _, hl⟩ := h; exact q3 hl
  | succ r ih => exact vh0 (fun _ _ hr => ih hr) h
private lemma yh0 {prev : Nat → Finset Sig → Prop} {target : Sig}
    (hs : ∀ k S, prev k S → S.card ≤ k + 1) : ∀ {k S}, px0 prev target k S → S.card ≤ k + 1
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
    · have ih := yh0 hs ht
      have hnb : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      rw [Finset.card_insert_of_notMem hnb] at ih
      have h1 := Finset.card_insert_le a (insert b U)
      have h2 := Finset.card_insert_le b U
      omega
theorem xh0 {r target k S} (h : mx0 r target k S) : S.card ≤ k + 1 := by
  induction r generalizing k S with
  | zero => obtain ⟨k', hk, hl⟩ := h; have := q4 hl; omega
  | succ r ih => exact yh0 (fun _ _ hr => ih hr) h
private lemma hh0 {prev : Nat → Finset Sig → Prop} {target : Sig}
    (hm : ∀ k S, prev k S → prev (k + 1) S) : ∀ {k S}, px0 prev target k S → px0 prev target (k + 1) S
  | 0, S, h => by
    rcases h with ⟨rfl, ht⟩ | ⟨U, a, rfl, ha, hf, hn⟩
    · exact Or.inl ⟨rfl, ht⟩
    · exact Or.inr (Or.inl ⟨U, a, rfl, ha, hf, hm 0 _ hn⟩)
  | k + 1, S, h => by
    rcases h with ⟨rfl, ht⟩ | ⟨U, a, rfl, ha, hf, hn⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, ht⟩
    · exact Or.inl ⟨rfl, ht⟩
    · exact Or.inr (Or.inl ⟨U, a, rfl, ha, hf, hm (k + 1) _ hn⟩)
    · exact Or.inr (Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, hh0 hm ht⟩)
theorem bh0 {r target k S} (h : mx0 r target k S) : mx0 r target (k + 1) S := by
  induction r generalizing k S with
  | zero => obtain ⟨k', hk, hl⟩ := h; exact ⟨k', by omega, hl⟩
  | succ r ih => exact hh0 (fun _ _ hr => ih hr) h
private lemma gh0 {target k' k S} (hk : k' ≤ k) (hl : Live false target k' S) : mx0 1 target k S := by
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
theorem fh0 {r target k S} (h : mx0 r target k S) : mx0 (r + 1) target k S := by
  induction r generalizing k S with
  | zero => obtain ⟨k', hk, hl⟩ := h; exact gh0 hk hl
  | succ r ih => exact zh0 (fun _ _ hr => ih hr) h
theorem ch0 {r T k S} (h : mx0 r T k S) {p q : Row} (diff : bit p T ≠ bit q T) :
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
theorem ph0 {r T k S} (h : mx0 r T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (p q : Row) (diff : bit p T ≠ bit q T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit p v = bit q v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := ch0 h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
private lemma mh0 {r target k U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (h : mx0 r target k (insert (bin d a b) U)) :
    mx0 r target (k + 1) (insert a (insert b U)) := by
  cases r with
  | zero =>
    obtain ⟨k', hk, hl⟩ := h
    exact ⟨k' + 1, by omega, Live.binary (Or.inl hd) ha hb hab hf hl⟩
  | succ r =>
    exact Or.inr (Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, h⟩)
private lemma rh0 {r k target} {w : List Sig} {z : Sig} {S} (h : mx0 r target k S)
    (hz : k7 w z ∨ z4 false w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ S', mx0 r target (k + 1) S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨S, bh0 h, ?_⟩
      intro a ha
      rcases (List.mem_append.mp (sub a ha)).imp id List.mem_singleton.mp with ha' | rfl
      · exact ha'
      · exact hw
    · have hp := jh0 h z hm
      rcases hz with hr | ⟨d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        rcases hd with hd2 | ⟨hf, _⟩
        · let U := S.erase (bin d a b)
          have ht : mx0 r target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
          exact ⟨insert a (insert b U), mh0 hd2 pa pb hab hf' ht, fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact ha
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hb
            · exact hu v hv⟩
        · exact Bool.noConfusion hf
  · refine ⟨S, bh0 h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma dh0 {r k target} {w : List Sig} {g : Gate} {S} (h : mx0 r target k S)
    (hg : g.op = GateOp.not) (sub : ∀ a ∈ S, a ∈ w ++ [gv w g]) :
    ∃ S', mx0 (r + 1) target k S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : gv w g ∈ S
  · by_cases hw : gv w g ∈ w
    · refine ⟨S, fh0 h, ?_⟩
      intro a ha
      rcases (List.mem_append.mp (sub a ha)).imp id List.mem_singleton.mp with ha' | e
      · exact ha'
      · exact e.symm ▸ hw
    · have hp := jh0 h _ hm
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
        have hS : mx0 r target k (insert (neg a) U) := (Finset.insert_erase hm').symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm''⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm'')).resolve_right (fun h => hne (hgv ▸ List.mem_singleton.mp h))
        have hfresh : neg a ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | hu'
          · exact hw (hgv.symm ▸ eq.symm ▸ haw)
          · exact Finset.notMem_erase (neg a) S hu'
        have step : mx0 (r + 1) target k (insert a U) := by
          cases k with
          | zero => exact Or.inr ⟨U, a, rfl, ha, hfresh, hS⟩
          | succ k => exact Or.inr (Or.inl ⟨U, a, rfl, ha, hfresh, hS⟩)
        exact ⟨insert a U, step, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact haw; exact hu v hv⟩
  · refine ⟨S, fh0 h, ?_⟩
    intro a ha
    have hn : a ≠ gv w g := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
theorem qb0 {r k target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hr : gs.countP isNot ≤ r) (hk : gs.countP (fun g => !isNot g) ≤ k)
    (hp : proper target) (hout : target ∈ execute gs w) :
    ∃ S, mx0 r target k S ∧ ∀ a ∈ S, a ∈ w := by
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
        exact rh0 hS rep' hsub
    · simp only [hnot, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at hr hk
      cases r with
      | zero => omega
      | succ r =>
        have hr' : gs.countP isNot ≤ r := by omega
        obtain ⟨S, hS, hsub⟩ := ih (r := r) (k := k) (w ++ [gv w g]) lg_gs hr' hk hout
        have hgop : g.op = GateOp.not := by
          cases hgo : g.op <;> simp only [isNot, hgo] at hnot <;> first | exact False.elim (Bool.false_ne_true hnot) | rfl
        exact dh0 hS hgop hsub
def kb0 (rest : List Nat) (a z : Nat) (ka : Bool) : List Nat :=
  z :: (bif ka then a :: rest else rest)
def zb0 (rest : List Nat) (a z : Nat) (ka : Bool) : List Sig :=
  W z :: kept ka (W a) (rest.map W)
theorem vb0 (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kb0 rest a z ka).map W).toFinset = (zb0 rest a z ka).toFinset := by
  ext v; cases ka <;> simp only [kb0, zb0, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem jb0 (rest : List Nat) (a z : Nat) (ka : Bool) :
    (kb0 rest a z ka).length = (zb0 rest a z ka).length := by
  cases ka <;> simp only [kb0, zb0, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidNotRaw {rest : List Nat} {a z x : Nat} {ka : Bool} (hx : x ∈ kb0 rest a z ka) :
    x = z ∨ (ka = true ∧ x = a) ∨ x ∈ rest := by
  cases ka <;> simp only [kb0, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr h))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr h)))
theorem yb0 {rest : List Nat} {a z : Nat} {ka : Bool} (nk : (zb0 rest a z ka).Nodup) :
    ((kb0 rest a z ka).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kb0 rest a z ka).map W).toFinset.card = (zb0 rest a z ka).length := by
    rw [vb0, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, jb0]
abbrev xb0 := Nat × Nat × Nat × Nat × List Nat × List Nat
def bb0 (T : Nat) (MTs XTs : List Nat) (bp : xb0) : Bool :=
  MTs.all (fun p => Nat.blt p 64 && tbF T p) &&
  XTs.all (fun q => Nat.blt q 64 && !(tbF T q)) &&
  Nat.beq bp.1 (Nat.sub (Nat.pow 2 XTs.length) 1) &&
  Nat.beq bp.2.1 (Nat.pow 2 XTs.length) &&
  Nat.beq bp.2.2.1 (pv0 XTs.length MTs.length) &&
  Nat.beq bp.2.2.2.1 (Nat.sub (Nat.pow 2 (Nat.mul MTs.length XTs.length)) 1) &&
  (bp.2.2.2.2.1 == MTs.map (Nat.pow 2)) &&
  (bp.2.2.2.2.2 == XTs.map (Nat.pow 2))
def gb0 (T : Nat) (MTs XTs : List Nat) (bp : xb0) : Prop :=
  MTs.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  XTs.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true ∧
  bp.1 = Nat.sub (Nat.pow 2 XTs.length) 1 ∧
  bp.2.1 = Nat.pow 2 XTs.length ∧
  bp.2.2.1 = pv0 XTs.length MTs.length ∧
  bp.2.2.2.1 = Nat.sub (Nat.pow 2 (Nat.mul MTs.length XTs.length)) 1 ∧
  bp.2.2.2.2.1 = MTs.map (Nat.pow 2) ∧
  bp.2.2.2.2.2 = XTs.map (Nat.pow 2)
theorem fb0 {T MTs XTs bp} (h : bb0 T MTs XTs bp = true) : gb0 T MTs XTs bp := by
  simp only [bb0, g6, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hM, hX⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨hM, hX, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, h5, h6⟩
def cb0 (u : Bool) (bp : xb0) : List Nat → Nat
  | [] => 0
  | w :: ws => Nat.lor (mkWI u bp.1 bp.2.1 bp.2.2.1 bp.2.2.2.1 bp.2.2.2.2.1 bp.2.2.2.2.2 w).2.2.2 (cb0 u bp ws)
def pb0 (u : Bool) (bp : xb0) (l : List Nat) : Bool :=
  !(Nat.beq (cb0 u bp l) bp.2.2.2.1)
theorem mb0 {u : Bool} {P Q : List Nat} {bp : xb0}
    (e1 : bp.1 = Nat.sub (Nat.pow 2 Q.length) 1)
    (e2 : bp.2.1 = Nat.pow 2 Q.length)
    (e3 : bp.2.2.1 = pv0 Q.length P.length)
    (e4 : bp.2.2.2.1 = Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1)
    (e5 : bp.2.2.2.2.1 = P.map (Nat.pow 2))
    (e6 : bp.2.2.2.2.2 = Q.map (Nat.pow 2)) :
    ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) → qy0 u P Q (cb0 u bp l) l
  | [], _ => ky0 u P Q
  | w :: ws, hlt => by
    have hw : WInv u P Q (mkWI u bp.1 bp.2.1 bp.2.2.1 bp.2.2.2.1 bp.2.2.2.2.1 bp.2.2.2.2.2 w) := by
      unfold mkWI; dsimp only; rw [e1, e2, e3, e4, e5, e6]
      exact jy0 u P Q (hlt w (List.mem_cons_self ..))
    have ih := mb0 (u := u) e1 e2 e3 e4 e5 e6 ws (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
    exact zy0 (vy0 hw) ih
theorem rb0 {u : Bool} {r T k : Nat} {MTs XTs : List Nat} {bp : xb0} {l : List Nat}
    (hSep : gb0 T MTs XTs bp) (hr : u = false → r = 0) (hlt : ∀ x ∈ l, x < 2 ^ 64)
    (hk : pb0 u bp l = true) : rx0 r (W T) k (l.map W).toFinset := by
  obtain ⟨hM, hX, e1, e2, e3, e4, e5, e6⟩ := hSep
  unfold pb0 at hk
  rw [Bool.not_eq_true', e4] at hk
  have hmc := mb0 (u := u) e1 e2 e3 e4 e5 e6 l hlt
  have hall : Nat.sub (Nat.pow 2 (Nat.mul MTs.length XTs.length)) 1 = 2 ^ (MTs.length * XTs.length) - 1 := rfl
  rw [hall] at hk
  obtain ⟨idx, hidx, htb⟩ := cv0 hmc.1 hk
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
  · obtain ⟨v, hv, hne'⟩ := ch0 run (p := ⟨MTs[i], hpi.1⟩) (q := ⟨XTs[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'
    rw [bit_W, bit_W]
    have hwx := hw0 x hx
    simp only [hu, ite_true] at hwx
    exact hwx
theorem db0 (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow, decide_eq_true rfl]
theorem qg0 {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h)]
theorem kg0 {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    cases h : Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p)
    · rfl
    · have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
      rw [g9, hwp, Bool.false_and, db0] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    cases h : Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p)
    · rfl
    · have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
      rw [g9, hwp, Bool.false_and, db0] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [g9, f0]
      by_cases hip : i = p
      · subst hip; rw [hwp, db0]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, qg0 hip]; rfl
        · rw [qg0 hip, qg0 hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    cases h : Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p)
    · rfl
    · have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
      rw [g9, f0, hwq, db0, Bool.or_true, Bool.true_and, qg0 hpq.symm] at e
      exact Bool.noConfusion e
abbrev Ch4D := Nat × Nat × Nat × Nat
abbrev Ch4M := Nat × Nat × Nat × Nat × Nat × Nat
def zg0 (T : Nat) (c : Ch4D) : Bool :=
  Nat.blt c.1 64 && Nat.blt c.2.1 64 && Nat.blt c.2.2.1 64 && Nat.blt c.2.2.2 64 &&
  tbF T c.1 && !(tbF T c.2.1) && tbF T c.2.2.1 && !(tbF T c.2.2.2)
def vg0 (c : Ch4D) : Ch4M :=
  let m0 := Nat.pow 2 c.1
  let m1 := Nat.pow 2 c.2.1
  let m2 := Nat.pow 2 c.2.2.1
  let m3 := Nat.pow 2 c.2.2.2
  (Nat.lor m0 m1, m0, Nat.lor m1 m2, m1, Nat.lor m2 m3, m2)
def jg0 (l : List Nat) (m : Ch4M) : Bool :=
  l.all fun w =>
    !(Nat.beq (Nat.land w m.1) m.2.1) &&
    !(Nat.beq (Nat.land w m.2.2.1) m.2.2.2.1) &&
    !(Nat.beq (Nat.land w m.2.2.2.2.1) m.2.2.2.2.2)
private lemma yg0 {d : Nat} (hd : d < 2) {a b : Sig} {p q : Row}
    (ha : bit p a = true → bit q a = true) (hb : bit p b = true → bit q b = true) :
    bit p (bin d a b) = true → bit q (bin d a b) = true := by
  intro hp
  rw [bit_bin] at hp ⊢
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · simp only [ite_true, Bool.and_eq_true] at hp ⊢; exact ⟨ha hp.1, hb hp.2⟩
  · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hp ⊢
    exact hp.imp ha hb
theorem xg0 {T k : Nat} {l : List Nat} (c : Ch4D)
    (hc : zg0 T c = true) (hk : jg0 l (vg0 c) = true) :
    rx0 1 (W T) k (l.map W).toFinset := by
  simp only [zg0, g6, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hc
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
    dsimp only [vg0] at hkw
    simp only [Bool.and_eq_true, Bool.not_eq_true', kg0 hne01, kg0 hne12, kg0 hne23] at hkw
    obtain ⟨⟨k01, k12⟩, k23⟩ := hkw
    rw [bit_W, bit_W, bit_W, bit_W]
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
    · cases hb1 : w.testBit c.2.1; rw [h0, hb1] at k01; exact Bool.noConfusion k01; rfl
    · cases hb2 : w.testBit c.2.2.1; rw [h1, hb2] at k12; exact Bool.noConfusion k12; rfl
    · cases hb3 : w.testBit c.2.2.2; rw [h2, hb3] at k23; exact Bool.noConfusion k23; rfl
  have core : ∀ k' S, px0 (mx0 0 (W T)) (W T) k' S →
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
          exact ⟨yg0 hd pa.1 pb.1, yg0 hd pa.2.1 pb.2.1, yg0 hd pa.2.2 pb.2.2⟩
        · exact hprop v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvu))
  intro run
  exact core k (l.map W).toFinset run hS
theorem hg0 {T k S} (h : Live false T k S) : Live true T k S := by
  induction h using Live.ind with
  | stop hp => exact Live.stop hp
  | binary hd ha hb hab hf _ ih => exact Live.binary (hd.elim (fun h2 => Or.inr ⟨rfl, by omega⟩) (fun h => Bool.noConfusion h.1)) ha hb hab hf ih
theorem bg0 {f : Row → Row} {r : Nat} {goal : Sig} (nc : ¬v9 (r9 f (observe goal))) :
    ∀ {k : Nat} {S : Finset Sig} (_h : mx0 r goal k S) {roots : List (Wire Row)} {p : Nat} {bank : List (Wire Row)}
      (_hp : Reach true roots p bank) (v : List Sig) (_hv : v.Nodup) (_heq : v.toFinset = S)
      (_hs : ∀ a ∈ v, j0 true bank (r9 f (observe a))),
      ∃ q next, Reach true roots q next ∧ j0 true next (r9 f (observe goal)) ∧
        q + mass ((v.map observe).map (r9 f)) ≤ p + k := by
  classical
  induction r with
  | zero =>
    rintro k S ⟨k', hk, hl⟩ roots p bank hp v hv heq hs
    have hr := d2 f (x2 (hg0 hl) v hv heq)
    have hsup : j1 true bank ((v.map observe).map (r9 f)) := by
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
        have hs' : ∀ x ∈ v', j0 true bank (r9 f (observe x)) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · have hev : r9 f (observe (neg a)) = inv (r9 f (observe a)) := by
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
        have hmass_v : mass ((v.map observe).map (r9 f)) =
            cost (r9 f (observe a)) + mass ((rest.map observe).map (r9 f)) := by
          have hm_eq := ((hperm.map observe).map (r9 f)).map cost |>.sum_eq
          change mass (((a :: rest).map observe).map (r9 f)) = mass ((v.map observe).map (r9 f)) at hm_eq
          rw [← hm_eq, List.map_cons, List.map_cons, j2]
        have hna_obs : r9 f (observe (neg a)) = inv (r9 f (observe a)) := by
          funext z; change bit (f z) (neg a) = !(bit (f z) a); exact bit_neg _ _
        have hmap_k : ((kept ka a rest).map observe).map (r9 f) =
            kept ka (r9 f (observe a)) ((rest.map observe).map (r9 f)) := by
          cases ka <;> rfl
        have hmass_v' : mass ((v'.map observe).map (r9 f)) =
            cost (r9 f (observe a)) + mass (kept ka (r9 f (observe a)) ((rest.map observe).map (r9 f))) := by
          change mass (((neg a :: kept ka a rest).map observe).map (r9 f)) = _
          rw [List.map_cons, List.map_cons, j2, hna_obs, j5, hmap_k]
        have hmk := j3 (r9 f (observe a)) ((rest.map observe).map (r9 f)) ka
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
        have hs' : ∀ x ∈ v', j0 true bank (r9 f (observe x)) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · have hev : r9 f (observe (neg a)) = inv (r9 f (observe a)) := by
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
        have hmass_v : mass ((v.map observe).map (r9 f)) =
            cost (r9 f (observe a)) + mass ((rest.map observe).map (r9 f)) := by
          have hm_eq := ((hperm.map observe).map (r9 f)).map cost |>.sum_eq
          change mass (((a :: rest).map observe).map (r9 f)) = mass ((v.map observe).map (r9 f)) at hm_eq
          rw [← hm_eq, List.map_cons, List.map_cons, j2]
        have hna_obs : r9 f (observe (neg a)) = inv (r9 f (observe a)) := by
          funext z; change bit (f z) (neg a) = !(bit (f z) a); exact bit_neg _ _
        have hmap_k : ((kept ka a rest).map observe).map (r9 f) =
            kept ka (r9 f (observe a)) ((rest.map observe).map (r9 f)) := by
          cases ka <;> rfl
        have hmass_v' : mass ((v'.map observe).map (r9 f)) =
            cost (r9 f (observe a)) + mass (kept ka (r9 f (observe a)) ((rest.map observe).map (r9 f))) := by
          change mass (((neg a :: kept ka a rest).map observe).map (r9 f)) = _
          rw [List.map_cons, List.map_cons, j2, hna_obs, j5, hmap_k]
        have hmk := j3 (r9 f (observe a)) ((rest.map observe).map (r9 f)) ka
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
        have hbin_obs : r9 f (observe (bin d a b)) = comb d (r9 f (observe a)) (r9 f (observe b)) := by
          rw [y7, d1]
        have hs' : ∀ x ∈ v', j0 true bank' (r9 f (observe x)) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [hbin_obs]; exact hcomb
          · rcases mem_kept hx with hxa | hx
            · rw [hxa]; exact hadv _ (hs a ha_mem)
            · rcases mem_kept hx with hxb | hx
              · rw [hxb]; exact hadv _ (hs b hb_mem)
              · exact hadv _ (hs x (List.mem_of_mem_erase (List.mem_of_mem_erase hx)))
        obtain ⟨q, next, hq, hg, hle⟩ := ih_k ht hp' v' hnd' heq' hs'
        have hmass_v : mass ((v.map observe).map (r9 f)) =
            cost (r9 f (observe a)) + (cost (r9 f (observe b)) + mass ((rest.map observe).map (r9 f))) := by
          have hm_eq := ((hperm.map observe).map (r9 f)).map cost |>.sum_eq
          change mass (((a :: b :: rest).map observe).map (r9 f)) = mass ((v.map observe).map (r9 f)) at hm_eq
          rw [← hm_eq, List.map_cons, List.map_cons, List.map_cons, List.map_cons, j2, j2]
        have hmap_k1 : ((kept ka a (kept kb b rest)).map observe).map (r9 f) =
            kept ka (r9 f (observe a)) (kept kb (r9 f (observe b)) ((rest.map observe).map (r9 f))) := by
          cases ka <;> cases kb <;> rfl
        have hmass_v' : mass ((v'.map observe).map (r9 f)) =
            cost (r9 f (observe (bin d a b))) +
            mass (kept ka (r9 f (observe a)) (kept kb (r9 f (observe b)) ((rest.map observe).map (r9 f)))) := by
          change mass (((bin d a b :: kept ka a (kept kb b rest)).map observe).map (r9 f)) = _
          rw [List.map_cons, List.map_cons, j2, hmap_k1]
        have hmk1 := j3 (r9 f (observe a)) (kept kb (r9 f (observe b)) ((rest.map observe).map (r9 f))) ka
        have hmk2 := j3 (r9 f (observe b)) ((rest.map observe).map (r9 f)) kb
        rw [← hbin_obs] at hcost
        exact ⟨q, next, hq, hg, by omega⟩
def gg0 (k : Nat) (l : List Nat) (c : CutV) : Bool :=
  match zk0 true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
theorem fg0 {r T Tp k : Nat} {R : List Nat} {l : List Nat} {c : CutV}
    (hTp : Nat.beq (g5 T) Tp = true) (hc : CutP true R Tp c)
    (nd : (l.map W).Nodup) (h : gg0 k l c = true) :
    rx0 r (W T) k (l.map W).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hwt : W Tp = W T ∨ W Tp = neg (W T) := by
    rw [← hTpEq]
    cases ht0 : T.testBit 0
    · left; simp only [ht0, Bool.false_eq_true, ite_false]
    · right; simp only [ht0, ite_true]; change W (Nat.xor T full) = neg (W T); exact cx0 T
  have ncT : ¬v9 (r9 f (observe (W T))) := by
    rcases hwt with e | e
    · rwa [← e]
    · intro hc'; apply nc
      have e2 : r9 f (observe (W Tp)) = inv (r9 f (observe (W T))) := by
        rw [e]; funext z; change bit (f z) (neg (W T)) = !(bit (f z) (W T)); exact bit_neg _ _
      rw [e2]; exact j4 hc'
  have loT : ∀ p bs, Reach true (roots.map observe) p bs → j0 true bs (r9 f (observe (W T))) → c.2.1 ≤ p := by
    intro p bs hbs ha
    rcases hwt with e | e
    · exact lo p bs hbs (e.symm ▸ ha)
    · apply lo p bs hbs
      have e2 : r9 f (observe (W Tp)) = inv (r9 f (observe (W T))) := by
        rw [e]; funext z; change bit (f z) (neg (W T)) = !(bit (f z) (W T)); exact bit_neg _ _
      rw [e2]; exact j6 rfl ha
  unfold gg0 at h
  cases hr0 : zk0 true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    rw [Nat.blt_eq] at h; simp only [Nat.add_eq] at h
    obtain ⟨hav, hs0⟩ := xk0 dom hP l 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    have hs_l : ∀ a ∈ l.map W, j0 true bank (r9 f (observe a)) := by
      intro a ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact hav x hx
    intro run
    obtain ⟨q, next, hq, hg, hle⟩ := bg0 ncT run hr (l.map W) nd rfl hs_l
    have hqle := loT q next hq hg
    have hsum := hk0 dom l
    have hmeq : ((l.map W).map observe).map (r9 f) = l.map (RF f) := by
      rw [List.map_map, List.map_map]; rfl
    rw [hmeq] at hle
    omega
theorem cg0 (f : Row → Row) (a : Sig) : jz0 f (neg a) = neg (jz0 f a) := by
  apply q5; intro r; rw [bit_neg, bit_rename, bit_rename, bit_neg]
private lemma pg0 {p1 p2 : Nat → Finset Sig → Prop} (f : Row → Row) (onto : Function.Surjective f)
    (hp : ∀ k S, p1 k S → p2 k (S.image (jz0 f))) :
    ∀ {T k S}, px0 p1 T k S → px0 p2 (jz0 f T) k (S.image (jz0 f))
  | T, k, S, h => by
    have inj := xz0 f onto
    obtain ⟨fz, fo⟩ := bz0 f
    have pp (v) (p : proper v) : proper (jz0 f v) :=
      ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
    induction k generalizing S with
    | zero =>
      rcases h with ⟨rfl, ht⟩ | ⟨U, a, rfl, ha, hfresh, hprev⟩
      · simp only [Finset.image_singleton]; exact Or.inl ⟨rfl, pp _ ht⟩
      · have fresh' : neg (jz0 f a) ∉ (insert a U).image (jz0 f) := by
          intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm
          exact hfresh (inj (eq.trans (cg0 f a).symm) ▸ hv)
        simp only [Finset.image_insert] at fresh' ⊢
        exact Or.inr ⟨U.image (jz0 f), jz0 f a, rfl, pp _ ha, fresh', by rw [← cg0, ← Finset.image_insert]; exact hp _ _ hprev⟩
    | succ k ih =>
      rcases h with ⟨rfl, ht⟩ | ⟨U, a, rfl, ha, hfresh, hprev⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, ht⟩
      · simp only [Finset.image_singleton]; exact Or.inl ⟨rfl, pp _ ht⟩
      · have fresh' : neg (jz0 f a) ∉ (insert a U).image (jz0 f) := by
          intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm
          exact hfresh (inj (eq.trans (cg0 f a).symm) ▸ hv)
        simp only [Finset.image_insert] at fresh' ⊢
        exact Or.inr (Or.inl ⟨U.image (jz0 f), jz0 f a, rfl, pp _ ha, fresh', by rw [← cg0, ← Finset.image_insert]; exact hp _ _ hprev⟩)
      · have fresh' : bin d (jz0 f a) (jz0 f b) ∉ (insert a (insert b U)).image (jz0 f) := by
          intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm
          exact hfresh (inj (eq.trans (yz0 f d a b).symm) ▸ hv)
        simp only [Finset.image_insert] at fresh' ⊢
        exact Or.inr (Or.inr ⟨U.image (jz0 f), jz0 f a, jz0 f b, d, hd, rfl, pp _ ha, pp _ hb, fun e => hab (inj e), fresh', by rw [← yz0, ← Finset.image_insert]; exact ih _ ht⟩)
theorem mg0 {r T k S} (h : mx0 r T k S) (f : Row → Row) (onto : Function.Surjective f) :
    mx0 r (jz0 f T) k (S.image (jz0 f)) := by
  induction r generalizing T k S with
  | zero => obtain ⟨k', hk, hl⟩ := h; exact ⟨k', hk, gz0 hl f onto⟩
  | succ r ih => exact pg0 f onto (fun _ _ hr => ih hr) h
theorem rg0 {r T k} (l : List Nat) (hT : rz0 T l = true) (s : List Nat)
    (h : rx0 r (W T) k ((s.map (permN l)).map W).toFinset) : rx0 r (W T) k (s.map W).toFinset := by
  simp only [rz0, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (_h : rx0 r (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      rx0 r (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show s.map (permN []) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : rx0 r (W (fz0 i T)) k ((s.map (fz0 i)).map W).toFinset := by
        apply ih hl' (fz0 i T) (s.map (fz0 i))
        have e1 : (s.map (fz0 i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (fz0 i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro run
      have onto : Function.Surjective (sig i) := fun r' => ⟨sig i r', (swap_facts ⟨i, hi⟩ r').2⟩
      have r2 := mg0 run (sig i) onto
      rw [← pz0 i hi T] at r2
      apply hs'
      have e : ((s.map (fz0 i)).map W).toFinset = (s.map W).toFinset.image (jz0 (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, pz0 i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
theorem dg0 {r k : Nat} {T : Sig} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (hNot : 0 < r → ∀ a ∈ ws, ∀ ka : Bool, neg a ∉ ws → proper (neg a) →
      (neg a :: kept ka a (ws.erase a)).length ≤ k + 1 →
      rx0 (r - 1) T k (neg a :: kept ka a (ws.erase a)).toFinset)
    (hBin : 0 < k → ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, d < 2 → ∀ ka kb : Bool, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (c7 ws a b d ka kb).length ≤ k →
      rx0 r T (k - 1) (c7 ws a b d ka kb).toFinset) :
    rx0 r T k ws.toFinset := by
  classical
  have stepNot : ∀ {r' k' S}, S = ws.toFinset → (∃ U a, S = insert a U ∧ proper a ∧ neg a ∉ S ∧ mx0 r' T k' (insert (neg a) U)) →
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
    have sc := xh0 hn_l
    have len : (neg a :: kept ka a rest).length ≤ k + 1 := by
      rw [← List.toFinset_card_of_nodup nd, eq]; exact sc
    exact hNot (Nat.succ_pos _) a am ka fresh hna len (eq.symm ▸ hn_l)
  have stepBin : ∀ {k'}, k = k' + 1 →
      (∀ (l' : Nat) {U a b d}, d < 2 → ws.toFinset = insert a (insert b U) → proper a → proper b → a ≠ b →
        bin d a b ∉ ws.toFinset → mx0 r T l' (insert (bin d a b) U) → l' ≤ k' → False) := by
    intro k' ek l' U a b d hd he ha hb hab hf tail hl
    subst ek
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self ..)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have fresh : bin d a b ∉ ws := fun h => hf (List.mem_toFinset.mpr h)
    have hz := jh0 tail _ (Finset.mem_insert_self ..)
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
    have sc := xh0 tail
    have len : (c7 ws a b d ka kb).length ≤ k' + 1 := by
      rw [← List.toFinset_card_of_nodup nd, eq]; omega
    have tail' : mx0 r T k' (insert (bin d a b) U) := by
      have hadd : ∀ m, mx0 r T (l' + m) (insert (bin d a b) U) := by
        intro m; induction m with
        | zero => exact tail
        | succ m ihm => exact bh0 ihm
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
def qf0 (r_ch k_ch n_ch4 thresh1 nl : Nat) (ch4ms : List (List Ch4M)) (cuts : List (List CutV))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (kid : List Nat) (h : Nat) : Bool :=
  bif Nat.blt h n_ch4 then
    Nat.beq r_ch 1 &&
    (match m6 ch4ms h with
     | some m => jg0 kid m
     | none => false)
  else bif Nat.blt h thresh1 then
    (match m6 cuts (Nat.sub h n_ch4) with
     | some c => gg0 k_ch kid c
     | none => false)
  else
    let d := Nat.sub h thresh1
    match nth perms (Nat.div d nl), m6 nx (Nat.mod d nl) with
    | some l, some st =>
      Nat.beq kid.length st.length &&
      (bif l.isEmpty then kid.all (fun w => mem1 w st) else kid.all (fun w => mem1 (permN l w) st))
    | _, _ => false
def kf0 (r_ch k_ch n_ch4 thresh1 nl : Nat) (bpM bpF : xb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx : List (List (List Nat))) (kid : List Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt (Nat.add k_ch 1) kid.length then some hs
  else
    let isFnot := Nat.blt 0 r_ch
    let sep := bif isFnot then pb0 true bpF kid else pb0 false bpM kid
    if sep then some hs
    else match hs with
      | h :: hs' => if qf0 r_ch k_ch n_ch4 thresh1 nl ch4ms cuts perms nx kid h then some hs' else none
      | [] => none
theorem zf0 {T Tp : Nat} {R MTs_m XTs_m MTs_f XTs_f : List Nat} {bpM bpF : xb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)}
    (hTp : Nat.beq (g5 T) Tp = true)
    (hSepM : gb0 T MTs_m XTs_m bpM)
    (hSepF : gb0 T MTs_f XTs_f bpF)
    (hCh4 : ch4s.all (zg0 T) = true)
    (hCut : ∀ c ∈ cuts, CutP true R Tp c)
    (hPerm : perms.all (rz0 T) = true)
    {r_ch k_ch : Nat} {next : List (List Nat)} (hn : dx0 r_ch T k_ch next)
    {kid hs hs' : List Nat} (nd : (kid.map W).Nodup) (sub : ∀ x ∈ kid, x < 2 ^ 64)
    (h : kf0 r_ch k_ch ch4s.length (ch4s.length + cuts.length) next.length bpM bpF
      (p9 (ch4s.map vg0)) (p9 cuts) perms (p9 next) kid hs = some hs') :
    rx0 r_ch (W T) k_ch (kid.map W).toFinset := by
  unfold kf0 at h
  dsimp only at h
  cases hsz : Nat.blt (Nat.add k_ch 1) kid.length
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
    cases hsep : bif Nat.blt 0 r_ch then pb0 true bpF kid else pb0 false bpM kid
    · simp only [hsep, Bool.false_eq_true, ↓reduceIte] at h
      cases hs with
      | nil => cases h
      | cons hd tl =>
        dsimp only at h
        cases hh : qf0 r_ch k_ch ch4s.length (ch4s.length + cuts.length) next.length
            (p9 (ch4s.map vg0)) (p9 cuts) perms (p9 next) kid hd
        · rw [hh] at h; cases h
        · unfold qf0 at hh; dsimp only at hh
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
                    simp only [rz0, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
                  apply rg0 l hsym kid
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
                        exact hdx.1 ⟨y, hy, mz0 l hlt5 he⟩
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
              | some c => rw [hg] at hh; exact fg0 hTp (hCut c (m7 hg)) nd hh
          · rw [h1, Bool.cond_true, Bool.and_eq_true] at hh
            obtain ⟨hr1, hm⟩ := hh
            have er1 : r_ch = 1 := Nat.eq_of_beq_eq_true hr1
            subst er1
            cases hg : m6 (p9 (ch4s.map vg0)) hd with
            | none => rw [hg] at hm; exact Bool.noConfusion hm
            | some m =>
              rw [hg] at hm
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (m7 hg)
              exact xg0 c (List.all_eq_true.mp hCh4 c hc) hm
    · simp only [hsep, ↓reduceIte] at h
      cases hb0 : Nat.blt 0 r_ch
      · rw [hb0, Bool.cond_false] at hsep
        have hr0 : r_ch = 0 := by
          by_contra hrp; have : 0 < r_ch := Nat.pos_of_ne_zero hrp
          have hbt : Nat.blt 0 r_ch = true := Nat.blt_eq.mpr this
          rw [hbt] at hb0; exact Bool.noConfusion hb0
        exact rb0 hSepM (fun _ => hr0) sub hsep
      · rw [hb0, Bool.cond_true] at hsep
        exact rb0 hSepF (fun hh => Bool.noConfusion hh) sub hsep
  · intro run
    have sc := xh0 run
    rw [List.toFinset_card_of_nodup nd, List.length_map] at sc
    rw [Nat.blt_eq] at hsz; simp only [Nat.add_eq] at hsz
    omega
def vf0 (r_ch k n_ch4 thresh1 nl_not : Nat) (bpM bpF : xb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not : List (List (List Nat))) (rest : List Nat) (a z : Nat) (ka : Bool) (hs : List Nat) : Option (List Nat) :=
  kf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not (kb0 rest a z ka) hs
def jf0 (r_ch k n_ch4 thresh1 nl_not : Nat) (bpM bpF : xb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not : List (List (List Nat))) (s : List Nat) (a : Nat) (pref as hs : List Nat) : Option (List Nat) :=
  let z := Nat.xor a full
  if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
  else match vf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not (pref ++ as) a z true hs with
    | none => none
    | some hs1 => vf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not (pref ++ as) a z false hs1
def yf0 (r_ch k n_ch4 thresh1 nl_not : Nat) (bpM bpF : xb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not : List (List (List Nat))) (s pref : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], hs => some hs
  | a :: as, hs =>
    match jf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s a pref as hs with
    | none => none
    | some hs' => yf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s (a :: pref) as hs'
def xf0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : xb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (hs : List Nat) : Option (List Nat) :=
  kf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (p4 rest a b z ka kb) hs
def hf0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : xb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (s : List Nat) (a b z : Nat) (pref bs hs : List Nat) : Option (List Nat) :=
  if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
  else match xf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (pref ++ bs) a b z true true hs with
    | none => none
    | some hs1 =>
    match xf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (pref ++ bs) a b z true false hs1 with
    | none => none
    | some hs2 =>
    match xf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (pref ++ bs) a b z false true hs2 with
    | none => none
    | some hs3 => xf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin (pref ++ bs) a b z false false hs3
def bf0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : xb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (s : List Nat) (a b : Nat) (pref bs hs : List Nat) : Option (List Nat) :=
  match hf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a b (Nat.land a b) pref bs hs with
  | none => none
  | some hs1 => hf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a b (Nat.lor a b) pref bs hs1
def gf0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : xb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (s : List Nat) (a : Nat) (pref : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], hs => some hs
  | b :: bs, hs =>
    match bf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a b pref bs hs with
    | none => none
    | some hs' => gf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a (b :: pref) bs hs'
def ff0 (r k_ch n_ch4 thresh1 nl_bin : Nat) (bpM bpF : xb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_bin : List (List (List Nat))) (s pref : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], hs => some hs
  | a :: as, hs =>
    match gf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a pref as hs with
    | none => none
    | some hs' => ff0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s (a :: pref) as hs'
def cf0 (r T k n_ch4 thresh1 nl_not nl_bin : Nat) (bpM bpF : xb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not nx_bin : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let hs1 := if Nat.blt 0 r then yf0 (Nat.sub r 1) k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s [] s hs else some hs
    match hs1 with
    | none => none
    | some hs2 =>
      if Nat.blt 0 k then ff0 r (Nat.sub k 1) n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s [] s hs2 else some hs2
def pf0 (r T k n_ch4 thresh1 nl_not nl_bin : Nat) (bpM bpF : xb0)
    (ch4ms : List (List Ch4M)) (cuts : List (List CutV)) (perms : List (List Nat))
    (nx_not nx_bin : List (List (List Nat))) : List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match cf0 r T k n_ch4 thresh1 nl_not nl_bin bpM bpF ch4ms cuts perms nx_not nx_bin s hs with
    | none => false
    | some hs' => pf0 r T k n_ch4 thresh1 nl_not nl_bin bpM bpF ch4ms cuts perms nx_not nx_bin ss hs'
theorem mf0 {r_ch k n_ch4 thresh1 nl_not : Nat} {bpM bpF : xb0}
    {ch4ms : List (List Ch4M)} {cuts : List (List CutV)} {perms : List (List Nat)}
    {nx_not : List (List (List Nat))} {s : List Nat} :
    ∀ (as pref hs hs_out : List Nat),
    yf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s pref as hs = some hs_out →
    ∀ a ∈ as, ∃ (rest hs' hs_r : List Nat), (a :: rest).Perm (pref ++ as) ∧
      jf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s a [] rest hs' = some hs_r := by
  intro as
  induction as with
  | nil => intro _ _ _ _ a ha; cases ha
  | cons hd tl ih =>
    intro pref hs hs_out hgo a ha
    unfold yf0 at hgo
    cases ht : jf0 r_ch k n_ch4 thresh1 nl_not bpM bpF ch4ms cuts perms nx_not s hd pref tl hs with
    | none => rw [ht] at hgo; cases hgo
    | some hs1 =>
      rw [ht] at hgo; dsimp only at hgo
      rcases List.mem_cons.mp ha with rfl | ha
      · refine ⟨pref ++ tl, hs, hs1, List.perm_middle.symm, ?_⟩
        simpa only [jf0, List.nil_append] using ht
      · obtain ⟨rest, hs', hs_r, hp', htr'⟩ := ih (hd :: pref) hs1 hs_out hgo a ha
        exact ⟨rest, hs', hs_r, hp'.trans List.perm_middle.symm, htr'⟩
theorem rf0 {r k_ch n_ch4 thresh1 nl_bin : Nat} {bpM bpF : xb0}
    {ch4ms : List (List Ch4M)} {cuts : List (List CutV)} {perms : List (List Nat)}
    {nx_bin : List (List (List Nat))} {s : List Nat} {a : Nat} :
    ∀ (bs pref hs hs_out : List Nat),
    gf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a pref bs hs = some hs_out →
    ∀ b ∈ bs, ∃ (rest hs' hs_r : List Nat), (b :: rest).Perm (pref ++ bs) ∧
      bf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a b [] rest hs' = some hs_r := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ b hb; cases hb
  | cons hd tl ih =>
    intro pref hs hs_out hgo b hb
    unfold gf0 at hgo
    cases hp : bf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s a hd pref tl hs with
    | none => rw [hp] at hgo; cases hgo
    | some hs1 =>
      rw [hp] at hgo; dsimp only at hgo
      rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨pref ++ tl, hs, hs1, List.perm_middle.symm, ?_⟩
        simpa only [bf0, hf0, List.nil_append] using hp
      · obtain ⟨rest, hs', hs_r, hpm, hpk⟩ := ih (hd :: pref) hs1 hs_out hgo b hb
        exact ⟨rest, hs', hs_r, hpm.trans List.perm_middle.symm, hpk⟩
theorem df0 {r k_ch n_ch4 thresh1 nl_bin : Nat} {bpM bpF : xb0}
    {ch4ms : List (List Ch4M)} {cuts : List (List CutV)} {perms : List (List Nat)}
    {nx_bin : List (List (List Nat))} {s : List Nat} :
    ∀ (as pref hs hs_out : List Nat),
    ff0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s pref as hs = some hs_out →
    ∀ x ∈ as, ∀ y ∈ as, x ≠ y →
      (∃ (rest hs' hs_r : List Nat), (x :: y :: rest).Perm (pref ++ as) ∧
        bf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s x y [] rest hs' = some hs_r) ∨
      (∃ (rest hs' hs_r : List Nat), (y :: x :: rest).Perm (pref ++ as) ∧
        bf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s y x [] rest hs' = some hs_r) := by
  intro as
  induction as with
  | nil => intro _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro pref hs hs_out hgo x hx y hy hxy
    unfold ff0 at hgo
    cases hb : gf0 r k_ch n_ch4 thresh1 nl_bin bpM bpF ch4ms cuts perms nx_bin s hd pref tl hs with
    | none => rw [hb] at hgo; cases hgo
    | some hs1 =>
      rw [hb] at hgo; dsimp only at hgo
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · obtain ⟨rest, hs', hs_r, hpm, hpk⟩ := rf0 tl pref hs hs1 hb y hy'
        exact Or.inl ⟨rest, hs', hs_r, (List.Perm.cons x hpm).trans List.perm_middle.symm, hpk⟩
      · obtain ⟨rest, hs', hs_r, hpm, hpk⟩ := rf0 tl pref hs hs1 hb x hx'
        exact Or.inr ⟨rest, hs', hs_r, (List.Perm.cons y hpm).trans List.perm_middle.symm, hpk⟩
      · obtain (⟨rest, hs', hs_r, hpm, hpk⟩ | ⟨rest, hs', hs_r, hpm, hpk⟩) := ih (hd :: pref) hs1 hs_out hgo x hx' y hy' hxy
        · exact Or.inl ⟨rest, hs', hs_r, hpm.trans List.perm_middle.symm, hpk⟩
        · exact Or.inr ⟨rest, hs', hs_r, hpm.trans List.perm_middle.symm, hpk⟩
theorem qc0 {r T Tp k : Nat} {R MTs_m XTs_m MTs_f XTs_f : List Nat} {bpM bpF : xb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)}
    {next_not next_bin : List (List Nat)} {s hs hs_out : List Nat}
    (hT : T < 2 ^ 64)
    (hTp : Nat.beq (g5 T) Tp = true)
    (hSepM : gb0 T MTs_m XTs_m bpM)
    (hSepF : gb0 T MTs_f XTs_f bpF)
    (hCh4 : ch4s.all (zg0 T) = true)
    (hCut : ∀ c ∈ cuts, CutP true R Tp c)
    (hPerm : perms.all (rz0 T) = true)
    (hN : 0 < r → dx0 (r - 1) T k next_not)
    (hB : 0 < k → dx0 r T (k - 1) next_bin)
    (h : cf0 r T k ch4s.length (ch4s.length + cuts.length) next_not.length next_bin.length bpM bpF
      (p9 (ch4s.map vg0)) (p9 cuts) perms (p9 next_not) (p9 next_bin) s hs = some hs_out) :
    rx0 r (W T) k (s.map W).toFinset := by
  unfold cf0 at h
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
    cases h1 : (if Nat.blt 0 r then yf0 (Nat.sub r 1) k ch4s.length (ch4s.length + cuts.length) next_not.length
        bpM bpF (p9 (ch4s.map vg0)) (p9 cuts) perms (p9 next_not) s [] s hs else some hs) with
    | none => rw [h1] at h; cases h
    | some hs2 =>
      rw [h1] at h; dsimp only at h
      apply dg0 ndW hTm
      · intro hr a' ha' ka fresh hprop hlen
        have hlt_r : Nat.blt 0 r = true := Nat.blt_eq.mpr hr
        simp only [hlt_r, ite_true] at h1
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨rest, hs', hs_r, hperm, htr⟩ := mf0 s [] hs hs2 h1 a ham
        rw [List.nil_append] at hperm
        set z := Nat.xor a full
        have hWz : W z = neg (W a) := cx0 a
        have hnot0 : W z ≠ zero := hWz.symm ▸ hprop.1
        have hnot1 : W z ≠ one := hWz.symm ▸ hprop.2
        have hfz : W z ∉ s.map W := hWz.symm ▸ fresh
        have hns := r7 hnot0 hnot1 hfz
        unfold jf0 at htr
        dsimp only at htr
        dsimp only [z] at hns
        simp only [hns, Bool.false_eq_true, ite_false, List.nil_append] at htr
        have rp : ((s.map W).erase (W a)).Perm (rest.map W) := by
          have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1; exact e1.symm
        have ndp : ((a :: rest).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
        simp only [List.map_cons, List.nodup_cons] at ndp
        have nk : (zb0 rest a z ka).Nodup := by
          refine List.nodup_cons.mpr ⟨?_, y9 ka (W a) _ ndp.2 ndp.1⟩
          intro hm; apply hfz
          rcases mem_kept hm with e | e
          · rw [e]; exact List.mem_map_of_mem ham
          · exact (hperm.map W).mem_iff.mp (List.mem_cons_of_mem _ e)
        have sub : ∀ x ∈ kb0 rest a z ka, x < 2 ^ 64 := by
          intro x hx
          rcases mem_kidNotRaw hx with hxz | ⟨_, hxa⟩ | hx
          · rw [hxz]; exact Nat.xor_lt_two_pow (lt a ham) fx0
          · rw [hxa]; exact lt a ham
          · exact lt x (hperm.mem_iff.mp (List.mem_cons_of_mem _ hx))
        have hn_r := hN hr
        have runBr : ∀ {hsA hsB}, vf0 (Nat.sub r 1) k ch4s.length (ch4s.length + cuts.length) next_not.length
            bpM bpF (p9 (ch4s.map vg0)) (p9 cuts) perms (p9 next_not) rest a z ka hsA = some hsB →
            rx0 (r - 1) (W T) k (zb0 rest a z ka).toFinset := by
          intro hsA hsB hbr
          rw [← vb0]
          exact zf0 hTp hSepM hSepF hCh4 hCut hPerm hn_r (yb0 nk) sub hbr
        have e_set : (neg (W a) :: kept ka (W a) ((s.map W).erase (W a))).toFinset = (zb0 rest a z ka).toFinset := by
          unfold zb0; rw [hWz]; ext v
          cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
        rw [e_set]
        cases hcb : vf0 (Nat.sub r 1) k ch4s.length (ch4s.length + cuts.length) next_not.length
            bpM bpF (p9 (ch4s.map vg0)) (p9 cuts) perms (p9 next_not) rest a z true hs' with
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
            bf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
              bpM bpF (p9 (ch4s.map vg0)) (p9 cuts) perms (p9 next_bin) s p1 p2 [] rest hs' = some hs_r →
            o < 2 → W (nb o p1 p2) = bin d (W a) (W c) →
            p1 < 2 ^ 64 → p2 < 2 ^ 64 →
            rx0 r (W T) (k - 1) (kidW rest p1 p2 (nb o p1 p2) ja jb).toFinset := by
          intro p1 p2 rest hs' hs_r o ja jb hperm hpk ho2 hW hp1 hp2
          set z := nb o p1 p2
          have hnot0 : W z ≠ zero := hW.symm ▸ hprop.1
          have hnot1 : W z ≠ one := hW.symm ▸ hprop.2
          have hfz : W z ∉ s.map W := hW.symm ▸ fresh
          have hns := r7 hnot0 hnot1 hfz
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
              hf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
                bpM bpF (p9 (ch4s.map vg0)) (p9 cuts) perms (p9 next_bin) s p1 p2 z [] rest hsA = some hsB →
              rx0 r (W T) (k - 1) (kidW rest p1 p2 z ja jb).toFinset := by
            intro hsA hsB hop
            unfold hf0 at hop
            simp only [hns, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hop
            cases h1' : xf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
                bpM bpF (p9 (ch4s.map vg0)) (p9 cuts) perms (p9 next_bin) rest p1 p2 z true true hsA with
            | none => rw [h1'] at hop; cases hop
            | some hs1 =>
              rw [h1'] at hop; dsimp only at hop
              cases h2' : xf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
                  bpM bpF (p9 (ch4s.map vg0)) (p9 cuts) perms (p9 next_bin) rest p1 p2 z true false hs1 with
              | none => rw [h2'] at hop; cases hop
              | some hs2 =>
                rw [h2'] at hop; dsimp only at hop
                cases h3' : xf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
                    bpM bpF (p9 (ch4s.map vg0)) (p9 cuts) perms (p9 next_bin) rest p1 p2 z false true hs2 with
                | none => rw [h3'] at hop; cases hop
                | some hs3 =>
                  rw [h3'] at hop; dsimp only at hop
                  rw [← p5]
                  cases ja <;> cases jb
                  · exact zf0 hTp hSepM hSepF hCh4 hCut hPerm hn_b (p7 nk) sub hop
                  · exact zf0 hTp hSepM hSepF hCh4 hCut hPerm hn_b (p7 nk) sub h3'
                  · exact zf0 hTp hSepM hSepF hCh4 hCut hPerm hn_b (p7 nk) sub h2'
                  · exact zf0 hTp hSepM hSepF hCh4 hCut hPerm hn_b (p7 nk) sub h1'
          unfold bf0 at hpk
          cases hr0 : hf0 r (Nat.sub k 1) ch4s.length (ch4s.length + cuts.length) next_bin.length
              bpM bpF (p9 (ch4s.map vg0)) (p9 cuts) perms (p9 next_bin) s p1 p2 (Nat.land p1 p2) [] rest hs' with
          | none => rw [hr0] at hpk; cases hpk
          | some hs1 =>
            rw [hr0] at hpk; dsimp only at hpk
            rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl
            · have ez : z = Nat.land p1 p2 := rfl
              rw [ez] at runOp; exact runOp hr0
            · have ez : z = Nat.lor p1 p2 := rfl
              rw [ez] at runOp; exact runOp hpk
        have hpairs := df0 s [] hs2 hs_out h a ham c hcm hac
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
theorem kc0 {r T Tp k : Nat} {R MTs_m XTs_m MTs_f XTs_f : List Nat} {bpM bpF : xb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)}
    {next_not next_bin : List (List Nat)}
    (hT : T < 2 ^ 64)
    (hTp : Nat.beq (g5 T) Tp = true)
    (hSepM : gb0 T MTs_m XTs_m bpM)
    (hSepF : gb0 T MTs_f XTs_f bpF)
    (hCh4 : ch4s.all (zg0 T) = true)
    (hCut : ∀ c ∈ cuts, CutP true R Tp c)
    (hPerm : perms.all (rz0 T) = true)
    (hN : 0 < r → dx0 (r - 1) T k next_not)
    (hB : 0 < k → dx0 r T (k - 1) next_bin) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    pf0 r T k ch4s.length (ch4s.length + cuts.length) next_not.length next_bin.length bpM bpF
      (p9 (ch4s.map vg0)) (p9 cuts) perms (p9 next_not) (p9 next_bin) Ws hs = true →
    dx0 r T k Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold pf0 at hl
    cases h1 : cf0 r T k ch4s.length (ch4s.length + cuts.length) next_not.length next_bin.length bpM bpF
        (p9 (ch4s.map vg0)) (p9 cuts) perms (p9 next_not) (p9 next_bin) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact qc0 hT hTp hSepM hSepF hCh4 hCut hPerm hN hB h1
      · exact kc0 hT hTp hSepM hSepF hCh4 hCut hPerm hN hB ss hs' hl st hst
def CfgR (T Tp : Nat) (R MTs_m XTs_m : List Nat) (bpM : xb0) (MTs_f XTs_f : List Nat) (bpF : xb0)
    (ch4s : List Ch4D) (cuts : List CutV) (perms : List (List Nat))
    (n0 n1 : Nat) (ch4ms : List (List Ch4M)) (cuts16 : List (List CutV)) : Prop :=
  T < 2 ^ 64 ∧ Nat.beq (g5 T) Tp = true ∧
  gb0 T MTs_m XTs_m bpM ∧ gb0 T MTs_f XTs_f bpF ∧
  ch4s.all (zg0 T) = true ∧ (∀ c ∈ cuts, CutP true R Tp c) ∧ perms.all (rz0 T) = true ∧
  n0 = ch4s.length ∧ n1 = ch4s.length + cuts.length ∧
  ch4ms = p9 (ch4s.map vg0) ∧ cuts16 = p9 cuts
theorem zc0 {T Tp : Nat} {R MTs_m XTs_m : List Nat} {bpM : xb0} {MTs_f XTs_f : List Nat} {bpF : xb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)} {n0 n1 : Nat}
    (hT : decide (T < 2 ^ 64) = true) (hTp : Nat.beq (g5 T) Tp = true)
    (hSM : bb0 T MTs_m XTs_m bpM = true)
    (hSF : bb0 T MTs_f XTs_f bpF = true)
    (hCh4 : ch4s.all (zg0 T) = true) (hCut : ∀ c ∈ cuts, CutP true R Tp c) (hPerm : perms.all (rz0 T) = true)
    (hn0 : n0 = ch4s.length) (hn1 : n1 = ch4s.length + cuts.length) :
    CfgR T Tp R MTs_m XTs_m bpM MTs_f XTs_f bpF ch4s cuts perms n0 n1 (p9 (ch4s.map vg0)) (p9 cuts) :=
  ⟨of_decide_eq_true hT, hTp, fb0 hSM, fb0 hSF, hCh4, hCut, hPerm, hn0, hn1, rfl, rfl⟩
theorem vc0 {r T Tp k n0 n1 nl_not nl_bin : Nat}
    {R MTs_m XTs_m : List Nat} {bpM : xb0} {MTs_f XTs_f : List Nat} {bpF : xb0}
    {ch4s : List Ch4D} {cuts : List CutV} {perms : List (List Nat)}
    {ch4ms : List (List Ch4M)} {cuts16 : List (List CutV)}
    {next_not next_bin Wpart : List (List Nat)} {nx_not nx_bin : List (List (List Nat))}
    (hs : List Nat)
    (hC : CfgR T Tp R MTs_m XTs_m bpM MTs_f XTs_f bpF ch4s cuts perms n0 n1 ch4ms cuts16)
    (hN : 0 < r → dx0 (r - 1) T k next_not)
    (hB : 0 < k → dx0 r T (k - 1) next_bin)
    (hn_not : nl_not = next_not.length) (hn_bin : nl_bin = next_bin.length)
    (hxn : nx_not = p9 next_not) (hxb : nx_bin = p9 next_bin)
    (h : pf0 r T k n0 n1 nl_not nl_bin bpM bpF ch4ms cuts16 perms nx_not nx_bin Wpart hs = true) :
    dx0 r T k Wpart := by
  obtain ⟨hT, hTp, hSM, hSF, hCh4, hCut, hPerm, e0, e1, ec, ecuts⟩ := hC
  subst e0 e1 ec ecuts hn_not hn_bin hxn hxb
  exact kc0 hT hTp hSM hSF hCh4 hCut hPerm hN hB Wpart hs h
theorem jc0 {r T K W'} (hI : dx0 r T K W')
    (h : W'.contains ([0, 1, 2, 3, 4, 5].map xN) = true) :
    rx0 r (W T) K (f5 [0, 1, 2, 3, 4, 5]).toFinset := by
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI ([0, 1, 2, 3, 4, 5].map xN) h
  simpa only [f5, List.map_map, Function.comp_def] using this
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := f5 [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem yc0 : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem xc0 (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← yc0, List.map_ofFn]; rfl
theorem hc0 : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
theorem bc0 (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (c6 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (c6 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (c6 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (c6 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (c6 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (c6 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (bc0 r)
  rw [he]; exact hc0 r
theorem gc0 (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem fc0 (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← v6, v8 _ _ _ (fun g hg => (h g hg).1), xc0]; rfl
def cc0 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem pc0 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (cc0 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [bc0]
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
theorem mc0 (x : Fin 6 → Bool) :
    sample (cc0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [pc0]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem rc0 {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← mc0 x]
  change (C.wires (List.ofFn (sample (cc0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← fc0 C h C.output (cc0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', gc0]
theorem dc0 {T_raw : Nat} {E} (hB : f6 (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := f8 hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (fc0 C legal C.output r).trans ((computes (sample r)).trans (gc0 T_raw r).symm)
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
theorem qp0 {u : Bool} {T L : Nat} {E} (hB : f6 T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (f8 hB).2.2.1
  have steps := x2 run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := y3 (g4 (f8 hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem kp0 (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem zp0 (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact kp0 g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma vp0 (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
private lemma jp0 (gs : List Gate)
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
private lemma yp0 (gs : List Gate) (h : gs.countP isNot = 1) :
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
private lemma xp0 (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma bp0 (p q : Nat) (hle : p &&& q = p) :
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
private lemma gp0 {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma fp0 (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
def cp0 (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma pp0 {T p0 p1 p2 p3 : Nat} (hnm : cp0 T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [cp0, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  by_contra hlt2
  have hle1 : C.gates.countP isNot ≤ 1 := by omega
  let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
  have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
    intro p hp
    rw [correct]; unfold fOf; have := hc0 ⟨p, hp⟩; simp only at this; rw [this]
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      zp0 C.gates (jp0 C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (bp0 p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  · have h1 : C.gates.countP isNot = 1 := by omega
    obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := yp0 C.gates h1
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
      zp0 pre (jp0 pre lgpre hpre) (x p0) (x p1) rfl (bp0 p0 p1 h01)
    have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
      zp0 pre (jp0 pre lgpre hpre) (x p1) (x p2) rfl (bp0 p1 p2 h12)
    have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
      zp0 pre (jp0 pre lgpre hpre) (x p2) (x p3) rfl (bp0 p2 p3 h23)
    have l01 : (preW p0).length = (preW p1).length := by
      dsimp only [preW, stepW]; rw [xp0, xp0]; simp only [x, List.length_ofFn]
    have l23 : (preW p2).length = (preW p3).length := by
      dsimp only [preW, stepW]; rw [xp0, xp0]; simp only [x, List.length_ofFn]
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        by_contra hv2t
        have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
        have := fp0 g hgop hpre12 h2t
        change gval p1 = true at this
        rw [hv1] at this; exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        by_contra hv3t
        have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
        have := fp0 g hgop hpre23 h3t
        change gval p2 = true at this
        rw [hv2] at this; exact Bool.noConfusion this
      have hstep23 := gp0 l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply zp0 post (jp0 post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
        rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := fp0 g hgop hpre01 hv1
      have hstep01 := gp0 l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply zp0 post (jp0 post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
        rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
theorem mp0 {T_raw Tp : Nat} {E} (hTp : Nat.beq (g5 T_raw) Tp = true)
    (hB : f6 Tp [0, 1, 2, 3, 4, 5] E = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    {r k : Nat} (hr : C.gates.countP isNot ≤ r) (hk : C.gates.countP (fun g => !isNot g) ≤ k)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    mx0 r (W T_raw) k theInputs.toFinset := by
  have b := f8 hB
  have hTpEq : (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) = Tp := Nat.eq_of_beq_eq_true hTp
  have hp_raw : proper (W T_raw) := by
    have hp_tp := b.2.2.2.2.2
    rw [← hTpEq] at hp_tp
    cases hb0 : T_raw.testBit 0
    · simp only [hb0, Bool.false_eq_true, ite_false] at hp_tp; exact hp_tp
    · simp only [hb0, ite_true] at hp_tp
      change proper (W (Nat.xor T_raw full)) at hp_tp
      rw [cx0] at hp_tp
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
      rw [cx0, bit_neg, bit_neg, eq]
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r' : Row := ⟨j, hj⟩
    exact (fc0 C legal C.output r').trans ((computes (sample r')).trans (gc0 T_raw r').symm)
  have hout : W T_raw ∈ execute C.gates theInputs := by
    cases h : (execute C.gates theInputs)[C.output]? with
    | none => exact False.elim (hp_raw.1 (by rw [← goalEq, List.getD_eq_getElem?_getD, h]; rfl))
    | some x =>
      have hx : W T_raw = x := by rw [← goalEq, List.getD_eq_getElem?_getD, h]; rfl
      rw [hx]; exact List.mem_of_getElem? h
  obtain ⟨S, hS, sub⟩ := qb0 C.gates theInputs legal hr hk hp_raw hout
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨p, q, hdiff, hiso⟩ := ess_raw a (List.mem_toFinset.mp ha)
      exact ph0 hS theInputs a sub p q hdiff hiso
  exact eq ▸ hS
theorem rp0 {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (g5 T) Tp = true)
    (hnm : cp0 T p0 p1 p2 p3 = true)
    (hB : f6 Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 3))
    (hr : rx0 2 (W T) (V - 3) theInputs.toFinset)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : f6 (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := pp0 hnm C legal correct
  have hsum := vp0 C.gates
  by_cases hn2 : C.gates.countP isNot = 2
  · exact hr (mp0 hTp hB C legal (by omega) (by omega) correct)
  · have h3 : 3 ≤ C.gates.countP isNot := by omega
    obtain ⟨k, hk, run⟩ := dc0 hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
    exact qp0 hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18374966859414961920
def w4 : Nat := 6124988953138320640
def w5 : Nat := 13889313184910721216
def w6 : Nat := 12659491613432581260
def w7 : Nat := 18446462603027742720
def w8 : Nat := 11574427654092267680
def w9 : Nat := 18446687779573189836
def w10 : Nat := 264913582878960
def w11 : Nat := 280375465148160
def w12 : Nat := 5787213827046133840
def w13 : Nat := 17361376567555522560
def w14 : Nat := 6125175870115086080
def w15 : Nat := 17361464872083148880
def w16 : Nat := 225176545447116
def w17 : Nat := 1081144286285725440
def w18 : Nat := 224300372118528
def w19 : Nat := 56075093029632
def w20 : Nat := 12297641735351828480
def w21 : Nat := 187647121205930
def w22 : Nat := 3674993371882992384
def w23 : Nat := 17721934948970067440
def w24 : Nat := 17216961135462248174
def w25 : Nat := 18085043209519168250
def w26 : Nat := 14699973487531969536
def w27 : Nat := 12249977906276641280
def w28 : Nat := 18446743803126611904
def w29 : Nat := 9838263505978427528
def w30 : Nat := 18446742978492890880
def w31 : Nat := 4919131752989213764
def w32 : Nat := 18446674533894045888
def w33 : Nat := 1030792151280
def w34 : Nat := 12658122850304700330
def w35 : Nat := 18446479095702163200
def w36 : Nat := 17294086455919964160
def w37 : Nat := 1080880403494997760
def w38 : Nat := 18446727516610621680
def w39 : Nat := 1085102528146640640
def w40 : Nat := 6075448601311466576
def w41 : Nat := 18226345803934399728
def w42 : Nat := 6147507294877799760
def w43 : Nat := 17197820544983690922
def w44 : Nat := 18446744009285042160
def w45 : Nat := 3746769490960921344
def w46 : Nat := 18442521884633399280
def w47 : Nat := 17365863605790044400
def w48 : Nat := 14754017507706719424
def w49 : Nat := 18422818335611355050
def w50 : Nat := 6076574518398440532
def w51 : Nat := 13522827173100698538
def w52 : Nat := 71776119077928960
def w53 : Nat := 4222124651642880
def w54 : Nat := 71777149870080240
def w55 : Nat := 18379188984066604800
def w56 : Nat := 18446650250148948650
def w57 : Nat := 18229723555195321596
def w58 : Nat := 868082074056920076
def w59 : Nat := 1085086035472220160
def w60 : Nat := 14757395255531667456
def w61 : Nat := 18446515585744367856
def w62 : Nat := 18446744069414584320
def w63 : Nat := 67555029245030640
def w64 : Nat := 17361641477111808240
def w65 : Nat := 3472328299461538032
def w66 : Nat := 67555025218437360
def w67 : Nat := 17361641477096079360
def w68 : Nat := 4042322160
def w69 : Nat := 18374966855136706560
def w70 : Nat := 4278255360
def w71 : Nat := 18446726485818470400
def w72 : Nat := 18446462603027804400
def w73 : Nat := 3689348818177884159
def w74 : Nat := 17339123139398922400
def w75 : Nat := 18085043208171727530
def w76 : Nat := 18446744072277895850
def w77 : Nat := 1431655765
def w78 : Nat := 18446738554676574970
def w79 : Nat := 17361641479790960800
def w80 : Nat := 1085102593918590815
def w81 : Nat := 361700865537824085
def w82 : Nat := 18062524867779689130
def w83 : Nat := 18446738211079191210
def w84 : Nat := 384219205929862485
def w85 : Nat := 18062524866437491370
def w86 : Nat := 18216212549936934912
def w87 : Nat := 230531523772616703
def w88 : Nat := 3689347714371287802
def w89 : Nat := 1347440720
def w90 : Nat := 67555026560635120
def w91 : Nat := 22518343081676880
def w92 : Nat := 18392700049520791551
def w93 : Nat := 18389322298260656127
def w94 : Nat := 17524617975665987583
def w95 : Nat := 1152641060690657520
def w96 : Nat := 12682043069369920250
def w97 : Nat := 18446667911054490362
def w98 : Nat := 14757395256879108176
def w99 : Nat := 14757395256957752576
def w100 : Nat := 18446518892869189632
def w101 : Nat := 18446667909622835882
def w102 : Nat := 12682042725772536490
def w103 : Nat := 4294967295
def w104 : Nat := 1152657617789587455
def w105 : Nat := 3689348814956609535
def w106 : Nat := 14757395258752942080
def w107 : Nat := 18446737480934750720
def w108 : Nat := 18014673391583296000
def w109 : Nat := 432070682126255615
def w110 : Nat := 3689348814822389759
def w111 : Nat := 14757395258887161856
def w112 : Nat := 18446727173013237920
def w113 : Nat := 17216961134316923562
def w114 : Nat := 18206079296167014560
def w115 : Nat := 1107620934310629215
def w116 : Nat := 1085102596613472255
def w117 : Nat := 18422801799987261600
def w118 : Nat := 3689348814948220799
def w119 : Nat := 14757395258761330816
def w120 : Nat := 18446738553244920490
def w121 : Nat := 18446687779573137408
def w122 : Nat := 16558530584415
def w123 : Nat := 18374950366740541440
def w124 : Nat := 23925739524281685
def w125 : Nat := 18446650245854003200
def w126 : Nat := 5862898733055
def w127 : Nat := 18446738210810818560
def w128 : Nat := 5520464631125
def w129 : Nat := 18229723554993205488
def w130 : Nat := 18446725308997413546
def w131 : Nat := 17361553176610775200
def w132 : Nat := 71777215720674815
def w133 : Nat := 14757390843741259976
def w134 : Nat := 5523327942655
def w135 : Nat := 18446738550381608960
def w136 : Nat := 18446738554423931120
def w137 : Nat := 18446738554592361210
def w138 : Nat := 1229782939392628053
def w139 : Nat := 18158790778514632704
def w140 : Nat := 18374961361856821760
def w141 : Nat := 18446650248717314730
def w142 : Nat := 18446743708620619520
def w143 : Nat := 3689348815887234935
def w144 : Nat := 14757395257822316680
def w145 : Nat := 18350759641977911978
def w146 : Nat := 18432388630837264128
def w147 : Nat := 17348130476082130944
def w148 : Nat := 1098613597627420671
def w149 : Nat := 17294086451893370880
def w150 : Nat := 18446742974197923840
def w151 : Nat := 18422812838053214890
def w152 : Nat := 14757390568863352968
def w153 : Nat := 18446738206784225280
def w154 : Nat := 3689348814813476727
def w155 : Nat := 14757395258896074888
def w156 : Nat := 70369822130240250
def w157 : Nat := 12297829382562492415
def w158 : Nat := 22518345776558320
def w159 : Nat := 3689330053465746090
def w160 : Nat := 1426085120
def w161 : Nat := 1157442766487179344
def w162 : Nat := 12682048588402896895
def w163 : Nat := 1152652098756610810
def w164 : Nat := 70932780505166064
def w165 : Nat := 17197820543842822826
def w166 : Nat := 18446686903399809024
def w167 : Nat := 1084258158781726464
def w168 : Nat := 18446744069682958335
def w169 : Nat := 4026593280
def w170 : Nat := 18446518897164156927
def w171 : Nat := 18446462603027808255
def w172 : Nat := 71777154148331760
def w173 : Nat := 1085102596596760320
def w174 : Nat := 1034834473200
def w175 : Nat := 384213686896885840
def w176 : Nat := 18379189044480249855
def w177 : Nat := 18446517793357560570
def w178 : Nat := 13455272148960213754
def w179 : Nat := 18446515585744334960
def w180 : Nat := 18446656872988537072
def w181 : Nat := 18446515581449404416
def w182 : Nat := 18446726691976900848
def w183 : Nat := 18085043205308416000
def w184 : Nat := 361700868401135615
def w185 : Nat := 71777218572845055
def w186 : Nat := 18446744073441177600
def w187 : Nat := 268374015
def w188 : Nat := 18446744073608952320
def w189 : Nat := 100599295
def w190 : Nat := 18422818334185269930
def w191 : Nat := 23925742387593215
def w192 : Nat := 18446744073451663520
def w193 : Nat := 257888095
def w194 : Nat := 16561393893375
def w195 : Nat := 18446727512315658240
def w196 : Nat := 14757320200119158920
def w197 : Nat := 18374873400926579200
def w198 : Nat := 18229723555127949560
def w199 : Nat := 18446687779573172360
def w200 : Nat := 18446727515178967200
def w201 : Nat := 4557430892032688127
def w202 : Nat := 18446686903399861248
def w203 : Nat := 1085102592586878975
def w204 : Nat := 18374966859163299840
def w205 : Nat := 18446674533893996544
def w206 : Nat := 13889313181676863488
def w207 : Nat := 18226345803733070064
def w208 : Nat := 17361588498421776384
def w209 : Nat := 1152657621816180735
def w210 : Nat := 18442521880339415040
def w211 : Nat := 4222193370136575
def w212 : Nat := 18446727516610560000
def w213 : Nat := 18446744073692839680
def w214 : Nat := 18446744073709486080
def w215 : Nat := 18442521884617670400
def w216 : Nat := 17361640450346250240
def w217 : Nat := 1099511627775
def w218 : Nat := 18446742978492825600
def w219 : Nat := 18442521884381737200
def w220 : Nat := 17361641481122672640
def w221 : Nat := 17361641481138339840
def w222 : Nat := 18446744073620093610
def w223 : Nat := 89458005
def w224 : Nat := 18446673709260324864
def w225 : Nat := 18446726485818408960
def w226 : Nat := 3617008645272435450
def w227 : Nat := 4210752250
def w228 : Nat := 14757395259826634751
def w229 : Nat := 3674993375305596672
def w230 : Nat := 4289396650
def w231 : Nat := 17361641481391046655
def w232 : Nat := 18446650250148970495
def w233 : Nat := 14757395259253972445
def w234 : Nat := 17361641481222616565
def w235 : Nat := 3472328297305632880
def w236 : Nat := 3526372319623704816
def w237 : Nat := 3689345506758095088
def w238 : Nat := 4294963440
def w239 : Nat := 14699973484109365248
def w240 : Nat := 18389322302287249407
def w241 : Nat := 13527612321865662463
def w242 : Nat := 17524617979692580863
def w243 : Nat := 12297829383904690175
def w244 : Nat := 4293984240
def w245 : Nat := 1080880407521591040
def w246 : Nat := 3689348817925239024
def w247 : Nat := 4294967040
def w248 : Nat := 3689348818161172224
def w249 : Nat := 3689348818177818624
def w250 : Nat := 17339123139651239850
def w251 : Nat := 17294086456171626240
def w252 : Nat := 12731870420579447024
def w253 : Nat := 17510262536820293376
def w254 : Nat := 17578661995559780352
def w255 : Nat := 17307597460976234736
def w256 : Nat := 17361429550272147696
def w257 : Nat := 14757395259573989616
def w258 : Nat := 14757395259809922816
def w259 : Nat := 18374966859431673855
def w260 : Nat := 17361641481390063600
def w261 : Nat := 1152640029898506240
def w262 : Nat := 18062524867863576490
def w263 : Nat := 14468034567615334600
def w264 : Nat := 14738254668489084040
def w265 : Nat := 18422818331321958400
def w266 : Nat := 16927600444109941482
def w267 : Nat := 4611474908973580287
def w268 : Nat := 3746770589600186367
def w269 : Nat := 18446744073456906480
def w270 : Nat := 13835269164735971328
def w271 : Nat := 14757395258765525184
def w272 : Nat := 71777214546251775
def w273 : Nat := 14757395258954271744
def w274 : Nat := 14757395258967588864
def w275 : Nat := 17578661999854747647
def w276 : Nat := 14757395259776105724
def w277 : Nat := 14757395259823292364
def w278 : Nat := 3435973836
def w279 : Nat := 18374966857988876800
def w280 : Nat := 18422818335359037600
def w281 : Nat := 17361553172568473600
def w282 : Nat := 14757395258967623816
def w283 : Nat := 14757394382794312704
def w284 : Nat := 18422818335527467690
def w285 : Nat := 18229723555194535152
def w286 : Nat := 18446744073709529770
def w287 : Nat := 18446744072648442048
def w288 : Nat := 18446744072837188608
def w289 : Nat := 14757382013288497344
def w290 : Nat := 18374966859414896640

def s0_T : Nat := 8391460049216894068
def s0_R : LN := [0,1,2]
def s0_E : L3 := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : f6 s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List d4 := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, d5 true s0_R s0_T s := zNil
def s0_C : List (Nat × L3) := []
def s0_t : Tabs := (s0_C.map (ck0 true s0_Z),[],[],[2,4,5,6],[0,7])
def s0_PM : LN := [4,16,32,64]
def s0_QM : LN := [1,128]
def s0_C16 := p9 s0_t.cuts
def s0_K16 := p9 (s0_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : kx0 true s0_R s0_T s0_E s0_t 0 0 3 4 2 4 85 255 s0_PM s0_QM s0_C16 s0_K16 := vx0 s0_B (pk0 s0_Z_ok (by decide)) (by decide +kernel)
def s0_P : LLN := []
def s0_d_2 : LLN := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : r5 true s0_T 2 s0_d_2 := jx0 (nl := 0) (nx := []) (gx0 s0_P 0 []) s0_cfg (r6 true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := r8 s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 6292750599097440084
def s1_R : LN := [0,1,2,3]
def s1_E : L3 := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : f6 s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List d4 := [(3689348814741910323,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_Z_ok : ∀ s ∈ s1_Z, d5 true s1_R s1_T s := mk0 (jq0 (w := 0) s1_B s0_B s0_L (by decide +kernel)) zNil
def s1_C : List (Nat × L3) := [(0,[])]
def s1_t : Tabs := (s1_C.map (ck0 true s1_Z),[],[],[2,4,8,9],[0,1,3,5])
def s1_PM : LN := [4,16,256,512]
def s1_QM : LN := [1,2,8,32]
def s1_C16 := p9 s1_t.cuts
def s1_K16 := p9 (s1_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : kx0 true s1_R s1_T s1_E s1_t 1 1 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := vx0 s1_B (pk0 s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_P : LLN := [[0]]
def s1_d_3 : LLN := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : r5 true s1_T 3 s1_d_3 := jx0 (nl := 0) (nx := []) (gx0 s1_P 1 [0]) s1_cfg (r6 true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := r8 s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 15625477333024561368
def s2_R : LN := [0,1,2]
def s2_E : L3 := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : f6 s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List d4 := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, d5 true s2_R s2_T s := zNil
def s2_C : List (Nat × L3) := []
def s2_t : Tabs := (s2_C.map (ck0 true s2_Z),[],[],[3,4,7],[1,2,5])
def s2_PM : LN := [8,16,128]
def s2_QM : LN := [2,4,32]
def s2_C16 := p9 s2_t.cuts
def s2_K16 := p9 (s2_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : kx0 true s2_R s2_T s2_E s2_t 0 0 7 3 3 8 73 511 s2_PM s2_QM s2_C16 s2_K16 := vx0 s2_B (pk0 s2_Z_ok (by decide)) (by decide +kernel)
def s2_P : LLN := []
def s2_d_2 : LLN := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : r5 true s2_T 2 s2_d_2 := jx0 (nl := 0) (nx := []) (gx0 s2_P 0 []) s2_cfg (r6 true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := r8 s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 15096296302146802048
def s3_R : LN := [0,1,2,3]
def s3_E : L3 := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : f6 s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List d4 := [(18374966859414961920,3,[2,1,0],true),(17361641481138401520,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_Z_ok : ∀ s ∈ s3_Z, d5 true s3_R s3_T s := mk0 (jq0 (w := 8) s3_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 4) s3_B s2_B s2_L (by decide +kernel)) zNil)
def s3_C : List (Nat × L3) := [(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (ck0 true s3_Z),[],[[]],[7,8,14],[0,3,5,6,9,10])
def s3_PM : LN := [128,256,16384]
def s3_QM : LN := [1,8,32,64,512,1024]
def s3_C16 := p9 s3_t.cuts
def s3_K16 := p9 (s3_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : kx0 true s3_R s3_T s3_E s3_t 2 2 63 3 6 64 4161 262143 s3_PM s3_QM s3_C16 s3_K16 := vx0 s3_B (pk0 s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_P : LLN := [[0,2,3,1]]
def s3_d_3 : LLN := [[w4,w0,w1,w2],[w0,w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : r5 true s3_T 3 s3_d_3 := jx0 (nl := 0) (nx := []) (gx0 s3_P 0 []) s3_cfg (r6 true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := p9 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : LLN := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : r5 true s3_T 4 s3_d_4 := jx0 (nl := 2) (nx := s3_x_3) (gx0 s3_P 4 [12816]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := r8 s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 6138499958182008112
def s4_R : LN := [0,1,2,3]
def s4_E : L3 := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : f6 s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List d4 := [(3689348814741910323,3,[0,3,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_Z_ok : ∀ s ∈ s4_Z, d5 true s4_R s4_T s := mk0 (jq0 (w := 0) s4_B s0_B s0_L (by decide +kernel)) zNil
def s4_C : List (Nat × L3) := [(0,[])]
def s4_t : Tabs := (s4_C.map (ck0 true s4_Z),[],[],[4,5,8,12],[0,6,9,13])
def s4_PM : LN := [16,32,256,4096]
def s4_QM : LN := [1,64,512,8192]
def s4_C16 := p9 s4_t.cuts
def s4_K16 := p9 (s4_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : kx0 true s4_R s4_T s4_E s4_t 1 1 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := vx0 s4_B (pk0 s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_P : LLN := [[0]]
def s4_d_3 : LLN := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : r5 true s4_T 3 s4_d_3 := jx0 (nl := 0) (nx := []) (gx0 s4_P 1 [0]) s4_cfg (r6 true s4_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := r8 s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 6291624682010466128
def s5_R : LN := [0,1,2,3]
def s5_E : L3 := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : f6 s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List d4 := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, d5 true s5_R s5_T s := zNil
def s5_C : List (Nat × L3) := []
def s5_t : Tabs := (s5_C.map (ck0 true s5_Z),[],[],[4,6,8,9,10],[0,2,5,11])
def s5_PM : LN := [16,64,256,512,1024]
def s5_QM : LN := [1,4,32,2048]
def s5_C16 := p9 s5_t.cuts
def s5_K16 := p9 (s5_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : kx0 true s5_R s5_T s5_E s5_t 0 0 15 5 4 16 69905 1048575 s5_PM s5_QM s5_C16 s5_K16 := vx0 s5_B (pk0 s5_Z_ok (by decide)) (by decide +kernel)
def s5_P : LLN := []
def s5_d_3 : LLN := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : r5 true s5_T 3 s5_d_3 := jx0 (nl := 0) (nx := []) (gx0 s5_P 0 []) s5_cfg (r6 true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := r8 s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 9182979761359585136
def s6_R : LN := [0,1,2,3]
def s6_E : L3 := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : f6 s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List d4 := [(12297829382473034410,3,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_Z_ok : ∀ s ∈ s6_Z, d5 true s6_R s6_T s := mk0 (jq0 (w := 1) s6_B s0_B s0_L (by decide +kernel)) zNil
def s6_C : List (Nat × L3) := [(0,[])]
def s6_t : Tabs := (s6_C.map (ck0 true s6_Z),[],[],[4,5,6,8,11,13,14],[0,7])
def s6_PM : LN := [16,32,64,256,2048,8192,16384]
def s6_QM : LN := [1,128]
def s6_C16 := p9 s6_t.cuts
def s6_K16 := p9 (s6_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : kx0 true s6_R s6_T s6_E s6_t 1 1 3 7 2 4 5461 16383 s6_PM s6_QM s6_C16 s6_K16 := vx0 s6_B (pk0 s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_P : LLN := [[0]]
def s6_d_3 : LLN := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : r5 true s6_T 3 s6_d_3 := jx0 (nl := 0) (nx := []) (gx0 s6_P 1 [0]) s6_cfg (r6 true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := r8 s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 8592999207785232192
def s7_R : LN := [0,1,2,3]
def s7_E : L3 := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : f6 s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List d4 := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, d5 true s7_R s7_T s := zNil
def s7_C : List (Nat × L3) := []
def s7_t : Tabs := (s7_C.map (ck0 true s7_Z),[],[],[6,9,10],[2,4,5,7,11])
def s7_PM : LN := [64,512,1024]
def s7_QM : LN := [4,16,32,128,2048]
def s7_C16 := p9 s7_t.cuts
def s7_K16 := p9 (s7_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : kx0 true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := vx0 s7_B (pk0 s7_Z_ok (by decide)) (by decide +kernel)
def s7_P : LLN := []
def s7_d_3 : LLN := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : r5 true s7_T 3 s7_d_3 := jx0 (nl := 0) (nx := []) (gx0 s7_P 0 []) s7_cfg (r6 true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := r8 s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 6872338001827951360
def s8_R : LN := [0,1,2,3,4]
def s8_E : L3 := [(0,14,15),(1,8,10),(2,10,14),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : f6 s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List d4 := [(18374966859414961920,5,[4,2,0,1],true),(12297829382473034410,4,[2,1,3,4],false),(17361641481138401520,4,[0,1,4,3],false),(3689348814741910323,4,[0,2,4,3],false),(3472328296227680304,3,[0,4,3],false),(14757395258967641292,4,[0,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_Z_ok : ∀ s ∈ s8_Z, d5 true s8_R s8_T s := mk0 (jq0 (w := 8) s8_B s3_B s3_L (by decide +kernel)) (mk0 (jq0 (w := 1) s8_B s4_B s4_L (by decide +kernel)) (mk0 (jq0 (w := 4) s8_B s5_B s5_L (by decide +kernel)) (mk0 (jq0 (w := 0) s8_B s6_B s6_L (by decide +kernel)) (mk0 (jq0 (w := 4) s8_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 2) s8_B s7_B s7_L (by decide +kernel)) zNil)))))
def s8_C : List (Nat × L3) := [(0,[(1,0,3)]),(0,[(3,0,3)]),(1,[]),(2,[]),(3,[(0,0,1)]),(0,[(0,1,2)]),(4,[]),(0,[(2,1,2)]),(5,[]),(3,[]),(0,[])]
def s8_t : Tabs := (s8_C.map (ck0 true s8_Z),[],[[]],[8,13,14,16,17,19,20,22,25,26,28],[0,3,5,6,10,11,15,23,29])
def s8_PM : LN := [256,8192,16384,65536,131072,524288,1048576,4194304,33554432,67108864,268435456]
def s8_QM : LN := [1,8,32,64,1024,2048,32768,8388608,536870912]
def s8_C16 := p9 s8_t.cuts
def s8_K16 := p9 (s8_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : kx0 true s8_R s8_T s8_E s8_t 11 11 511 11 9 512 (ofL [18049651735527937,1075843080]) (ofL [1152921504606846975,549755813887]) s8_PM s8_QM s8_C16 s8_K16 := vx0 s8_B (pk0 s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_P : LLN := [[8,10,9,3,2,6,11,5,0,1,12,13,14,15,16,19],[20,7,17,18,4,21,22,23]]
def s8_d_3 : LLN := [[w6,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : r5 true s8_T 3 s8_d_3 := jx0 (nl := 0) (nx := []) (gx0 s8_P 0 []) s8_cfg (r6 true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := p9 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
def s8_d_4 : LLN := [[w8,w2,w3,w7,w9],[w10,w8,w1,w3,w7],[w11,w8,w1,w2,w7],[w12,w2,w3,w7,w9],[w12,w1,w13,w3,w7],[w11,w12,w1,w2,w7],[w14,w0,w1,w2,w7],[w0,w1,w15,w3,w7],[w11,w0,w2,w7,w9],[w16,w11,w0,w2,w7],[w17,w0,w1,w2,w7],[w18,w11,w0,w2,w7],[w19,w11,w0,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : r5 true s8_T 4 s8_d_4 := jx0 (nl := 1) (nx := s8_x_3) (gx0 s8_P 3 [2438]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := p9 s8_d_4
theorem s8_n_4 : 13 = s8_d_4.length := rfl
def s8_d_5 : LLN := [[w8,w0,w1,w2,w3,w7],[w8,w1,w2,w3,w7],[w12,w1,w2,w3,w7],[w20,w0,w1,w2,w3,w7],[w21,w0,w1,w2,w3,w7],[w0,w2,w3,w7,w9],[w16,w0,w2,w3,w7],[w0,w1,w13,w2,w3,w7],[w10,w0,w1,w2,w3,w7],[w11,w0,w1,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : r5 true s8_T 5 s8_d_5 := jx0 (nl := 13) (nx := s8_x_4) (gx0 s8_P 65 [13232480974651634500,7724435440263185472,2162210005165613115,6599268966577767608,797642615904346155,5983035]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := p9 s8_d_5
theorem s8_n_5 : 10 = s8_d_5.length := rfl
def s8_d_6 : LLN := [[w0,w1,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : r5 true s8_T 6 s8_d_6 := jx0 (nl := 10) (nx := s8_x_5) (gx0 s8_P 46 [12976014792507924482,2378464790694865729,5420279046002647984,22748691]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := r8 s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 18325426507588107856
def s9_R : LN := [0,1,2,3]
def s9_E : L3 := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : f6 s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List d4 := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, d5 true s9_R s9_T s := zNil
def s9_C : List (Nat × L3) := []
def s9_t : Tabs := (s9_C.map (ck0 true s9_Z),[],[],[4,6,9,10,13],[0,2,5,7,8])
def s9_PM : LN := [16,64,512,1024,8192]
def s9_QM : LN := [1,4,32,128,256]
def s9_C16 := p9 s9_t.cuts
def s9_K16 := p9 (s9_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : kx0 true s9_R s9_T s9_E s9_t 0 0 31 5 5 32 1082401 33554431 s9_PM s9_QM s9_C16 s9_K16 := vx0 s9_B (pk0 s9_Z_ok (by decide)) (by decide +kernel)
def s9_P : LLN := []
def s9_d_3 : LLN := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : r5 true s9_T 3 s9_d_3 := jx0 (nl := 0) (nx := []) (gx0 s9_P 0 []) s9_cfg (r6 true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := r8 s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 1391633519499809616
def s10_R : LN := [0,1,2,3]
def s10_E : L3 := [(0,4,5),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : f6 s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List d4 := [(6148914691236517205,3,[1,3,2],false),(3689348814741910323,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ s ∈ s10_Z, d5 true s10_R s10_T s := mk0 (jq0 (w := 0) s10_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 0) s10_B s0_B s0_L (by decide +kernel)) zNil)
def s10_C : List (Nat × L3) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (ck0 true s10_Z),[],[[],[0,2]],[4,6,8,9,12],[0,1,2,5,7,10,11,13,14])
def s10_PM : LN := [16,64,256,512,4096]
def s10_QM : LN := [1,2,4,32,128,1024,2048,8192,16384]
def s10_C16 := p9 s10_t.cuts
def s10_K16 := p9 (s10_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : kx0 true s10_R s10_T s10_E s10_t 2 2 511 5 9 512 68853957121 35184372088831 s10_PM s10_QM s10_C16 s10_K16 := vx0 s10_B (pk0 s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_P : LLN := [[0,3,1,2]]
def s10_d_3 : LLN := [[w22,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : r5 true s10_T 3 s10_d_3 := jx0 (nl := 0) (nx := []) (gx0 s10_P 0 []) s10_cfg (r6 true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := p9 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
def s10_d_4 : LLN := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : r5 true s10_T 4 s10_d_4 := jx0 (nl := 1) (nx := s10_x_3) (gx0 s10_P 4 [12816]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := r8 s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 18407618454937206644
def s11_R : LN := [0,1,2,3]
def s11_E : L3 := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : f6 s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List d4 := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, d5 true s11_R s11_T s := zNil
def s11_C : List (Nat × L3) := []
def s11_t : Tabs := (s11_C.map (ck0 true s11_Z),[],[],[2,4,5,8,9,11],[0,1,3,7])
def s11_PM : LN := [4,16,32,256,512,2048]
def s11_QM : LN := [1,2,8,128]
def s11_C16 := p9 s11_t.cuts
def s11_K16 := p9 (s11_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : kx0 true s11_R s11_T s11_E s11_t 0 0 15 6 4 16 1118481 16777215 s11_PM s11_QM s11_C16 s11_K16 := vx0 s11_B (pk0 s11_Z_ok (by decide)) (by decide +kernel)
def s11_P : LLN := []
def s11_d_3 : LLN := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : r5 true s11_T 3 s11_d_3 := jx0 (nl := 0) (nx := []) (gx0 s11_P 0 []) s11_cfg (r6 true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := r8 s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 6148842101994230608
def s12_R : LN := [0,1,2,3,4]
def s12_E : L3 := [(0,4,5),(1,8,10),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : f6 s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List d4 := [(217020518514230019,3,[0,4,3],false),(1085102592571150095,4,[0,1,3,4],false),(3689348814741910323,4,[0,2,4,3],false),(18374966859414961920,4,[4,2,1,0],true),(281470681808895,5,[0,1,2,3],false),(1080880403494997760,3,[4,0,1],true),(6148914691236517205,4,[1,3,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_Z_ok : ∀ s ∈ s12_Z, d5 true s12_R s12_T s := mk0 (jq0 (w := 0) s12_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 0) s12_B s4_B s4_L (by decide +kernel)) (mk0 (jq0 (w := 0) s12_B s1_B s1_L (by decide +kernel)) (mk0 (jq0 (w := 8) s12_B s9_B s9_L (by decide +kernel)) (mk0 (jq0 (w := 0) s12_B s10_B s10_L (by decide +kernel)) (mk0 (jq0 (w := 8) s12_B s2_B s2_L (by decide +kernel)) (mk0 (jq0 (w := 0) s12_B s11_B s11_L (by decide +kernel)) zNil))))))
def s12_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,1,3)]),(4,[(3,1,3)]),(5,[]),(6,[]),(4,[])]
def s12_t : Tabs := (s12_C.map (ck0 true s12_Z),[],[[]],[4,6,8,9,12,16,18,30],[0,1,2,7,10,11,13,14,19,25,27,31])
def s12_PM : LN := [16,64,256,512,4096,65536,262144,1073741824]
def s12_QM : LN := [1,2,4,128,1024,2048,8192,16384,524288,33554432,134217728,2147483648]
def s12_C16 := p9 s12_t.cuts
def s12_K16 := p9 (s12_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : kx0 true s12_R s12_T s12_E s12_t 9 9 4095 8 12 4096 (ofL [281543712968705,16781313]) (ofL [1152921504606846975,68719476735]) s12_PM s12_QM s12_C16 s12_K16 := vx0 s12_B (pk0 s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_P : LLN := [[2,8,3,1,7,0,5,10,4,9,6,11,12,13,14]]
def s12_d_4 : LLN := [[w0,w1,w23,w3,w7],[w22,w4,w0,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : r5 true s12_T 4 s12_d_4 := jx0 (nl := 0) (nx := []) (gx0 s12_P 1 [5]) s12_cfg (r6 true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := p9 s12_d_4
theorem s12_n_4 : 2 = s12_d_4.length := rfl
def s12_d_5 : LLN := [[w0,w1,w24,w2,w3,w7],[w0,w1,w2,w25,w3,w7],[w4,w0,w1,w2,w3,w7],[w0,w26,w2,w3,w7],[w22,w0,w1,w2,w3,w7],[w22,w0,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : r5 true s12_T 5 s12_d_5 := jx0 (nl := 2) (nx := s12_x_4) (gx0 s12_P 28 [587021701108205369,108465732347392]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := p9 s12_d_5
theorem s12_n_5 : 6 = s12_d_5.length := rfl
def s12_d_6 : LLN := [[w0,w1,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : r5 true s12_T 6 s12_d_6 := jx0 (nl := 6) (nx := s12_x_5) (gx0 s12_P 48 [4701956078566638736,1169575816275887361,2382739638266827009,8465]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := r8 s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 17717166435758769408
def s13_R : LN := [0,1,2,3,4]
def s13_E : L3 := [(0,8,9),(1,20,22),(2,8,12),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s13_B : f6 s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List d4 := [(3689348814741910323,5,[0,2,4,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ s ∈ s13_Z, d5 true s13_R s13_T s := mk0 (jq0 (w := 0) s13_B s3_B s3_L (by decide +kernel)) zNil
def s13_C : List (Nat × L3) := [(0,[])]
def s13_t : Tabs := (s13_C.map (ck0 true s13_Z),[],[],[8,21,22,26,28],[0,5,6,9,12,17,18,20,27])
def s13_PM : LN := [256,2097152,4194304,67108864,268435456]
def s13_QM : LN := [1,32,64,512,4096,131072,262144,1048576,134217728]
def s13_C16 := p9 s13_t.cuts
def s13_K16 := p9 (s13_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : kx0 true s13_R s13_T s13_E s13_t 1 1 511 5 9 512 68853957121 35184372088831 s13_PM s13_QM s13_C16 s13_K16 := vx0 s13_B (pk0 s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_P : LLN := [[0]]
def s13_d_5 : LLN := [[w0,w1,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : r5 true s13_T 5 s13_d_5 := jx0 (nl := 0) (nx := []) (gx0 s13_P 2 [2528]) s13_cfg (r6 true s13_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := r8 s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 18435766382111555544
def s14_R : LN := [0,1,2,3]
def s14_E : L3 := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : f6 s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List d4 := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, d5 true s14_R s14_T s := zNil
def s14_C : List (Nat × L3) := []
def s14_t : Tabs := (s14_C.map (ck0 true s14_Z),[],[],[3,4,8,9],[0,1,2,5])
def s14_PM : LN := [8,16,256,512]
def s14_QM : LN := [1,2,4,32]
def s14_C16 := p9 s14_t.cuts
def s14_K16 := p9 (s14_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : kx0 true s14_R s14_T s14_E s14_t 0 0 15 4 4 16 4369 65535 s14_PM s14_QM s14_C16 s14_K16 := vx0 s14_B (pk0 s14_Z_ok (by decide)) (by decide +kernel)
def s14_P : LLN := []
def s14_d_3 : LLN := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : r5 true s14_T 3 s14_d_3 := jx0 (nl := 0) (nx := []) (gx0 s14_P 0 []) s14_cfg (r6 true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := r8 s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 5998886239397237568
def s15_R : LN := [0,1,2,3]
def s15_E : L3 := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : f6 s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List d4 := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[2,0,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_Z_ok : ∀ s ∈ s15_Z, d5 true s15_R s15_T s := mk0 (jq0 (w := 0) s15_B s2_B s2_L (by decide +kernel)) (mk0 (jq0 (w := 8) s15_B s2_B s2_L (by decide +kernel)) zNil)
def s15_C : List (Nat × L3) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (ck0 true s15_Z),[],[[]],[6,9,12],[1,2,4,7,11,13])
def s15_PM : LN := [64,512,4096]
def s15_QM : LN := [2,4,16,128,2048,8192]
def s15_C16 := p9 s15_t.cuts
def s15_K16 := p9 (s15_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : kx0 true s15_R s15_T s15_E s15_t 2 2 63 3 6 64 4161 262143 s15_PM s15_QM s15_C16 s15_K16 := vx0 s15_B (pk0 s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_P : LLN := [[0,2,1,3]]
def s15_d_3 : LLN := [[w12,w1,w2,w3],[w22,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : r5 true s15_T 3 s15_d_3 := jx0 (nl := 0) (nx := []) (gx0 s15_P 0 []) s15_cfg (r6 true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := p9 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : LLN := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : r5 true s15_T 4 s15_d_4 := jx0 (nl := 2) (nx := s15_x_3) (gx0 s15_P 4 [12816]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := r8 s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 3836914051296752896
def s16_R : LN := [0,1,2,3,4]
def s16_E : L3 := [(0,8,9),(1,13,15),(2,9,13),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : f6 s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List d4 := [(12297829382473034410,5,[1,3,2,4],false),(5787213827046133840,3,[1,4,3],false),(18374686483949813760,3,[2,1,0],true),(868082074056920076,3,[0,3,4],false),(14757395258967641292,5,[0,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, d5 true s16_R s16_T s := mk0 (jq0 (w := 1) s16_B s15_B s15_L (by decide +kernel)) (mk0 (jq0 (w := 4) s16_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 24) s16_B s2_B s2_L (by decide +kernel)) (mk0 (jq0 (w := 2) s16_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 2) s16_B s10_B s10_L (by decide +kernel)) zNil))))
def s16_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,2)]),(4,[])]
def s16_t : Tabs := (s16_C.map (ck0 true s16_Z),[],[[]],[8,13,14,19,21,26,28,29],[0,3,5,6,9,15,23,27,30])
def s16_PM : LN := [256,8192,16384,524288,2097152,67108864,268435456,536870912]
def s16_QM : LN := [1,8,32,64,512,32768,8388608,134217728,1073741824]
def s16_C16 := p9 s16_t.cuts
def s16_K16 := p9 (s16_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : kx0 true s16_R s16_T s16_E s16_t 6 6 511 8 9 512 9241421688590303745 (ofL [1152921504606846975,4095]) s16_PM s16_QM s16_C16 s16_K16 := vx0 s16_B (pk0 s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_P : LLN := [[5,0,1,2,3,4,6,7]]
def s16_d_5 : LLN := [[w27,w1,w2,w3,w7],[w0,w5,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : r5 true s16_T 5 s16_d_5 := jx0 (nl := 0) (nx := []) (gx0 s16_P 14 [162135231299707409]) s16_cfg (r6 true s16_T 4) rfl rfl (by decide +kernel)
def s16_x_5 := p9 s16_d_5
theorem s16_n_5 : 2 = s16_d_5.length := rfl
def s16_d_6 : LLN := [[w0,w1,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : r5 true s16_T 6 s16_d_6 := jx0 (nl := 2) (nx := s16_x_5) (gx0 s16_P 21 [5323378308953280992,129692222018]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := r8 s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 8608427554949777216
def s17_R : LN := [0,1,2,3,4]
def s17_E : L3 := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : f6 s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List d4 := [(281470681808895,5,[0,2,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_Z_ok : ∀ s ∈ s17_Z, d5 true s17_R s17_T s := mk0 (jq0 (w := 0) s17_B s15_B s15_L (by decide +kernel)) zNil
def s17_C : List (Nat × L3) := [(0,[])]
def s17_t : Tabs := (s17_C.map (ck0 true s17_Z),[],[],[6,9,10,18,20,29],[1,2,4,7,11,13,19,31])
def s17_PM : LN := [64,512,1024,262144,1048576,536870912]
def s17_QM : LN := [2,4,16,128,2048,8192,524288,2147483648]
def s17_C16 := p9 s17_t.cuts
def s17_K16 := p9 (s17_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : kx0 true s17_R s17_T s17_E s17_t 1 1 255 6 8 256 1103823438081 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := vx0 s17_B (pk0 s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_P : LLN := [[0]]
def s17_d_5 : LLN := [[w0,w1,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : r5 true s17_T 5 s17_d_5 := jx0 (nl := 0) (nx := []) (gx0 s17_P 2 [1504]) s17_cfg (r6 true s17_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := r8 s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 16127636353814945744
def s18_R : LN := [0,1,2,3]
def s18_E : L3 := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : f6 s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List d4 := [(12297829382473034410,3,[2,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_Z_ok : ∀ s ∈ s18_Z, d5 true s18_R s18_T s := mk0 (jq0 (w := 1) s18_B s2_B s2_L (by decide +kernel)) zNil
def s18_C : List (Nat × L3) := [(0,[])]
def s18_t : Tabs := (s18_C.map (ck0 true s18_Z),[],[],[4,7,8,9],[0,1,2,5])
def s18_PM : LN := [16,128,256,512]
def s18_QM : LN := [1,2,4,32]
def s18_C16 := p9 s18_t.cuts
def s18_K16 := p9 (s18_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : kx0 true s18_R s18_T s18_E s18_t 1 1 15 4 4 16 4369 65535 s18_PM s18_QM s18_C16 s18_K16 := vx0 s18_B (pk0 s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_P : LLN := [[0]]
def s18_d_3 : LLN := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : r5 true s18_T 3 s18_d_3 := jx0 (nl := 0) (nx := []) (gx0 s18_P 1 [0]) s18_cfg (r6 true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := r8 s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 18446708687473991632
def s19_R : LN := [0,1,2,3,4]
def s19_E : L3 := [(0,4,5),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : f6 s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List d4 := [(281470681808895,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_Z_ok : ∀ s ∈ s19_Z, d5 true s19_R s19_T s := mk0 (jq0 (w := 0) s19_B s18_B s18_L (by decide +kernel)) zNil
def s19_C : List (Nat × L3) := [(0,[])]
def s19_t : Tabs := (s19_C.map (ck0 true s19_Z),[],[],[4,7,8,9,16,21],[0,1,2,5,13])
def s19_PM : LN := [16,128,256,512,65536,2097152]
def s19_QM : LN := [1,2,4,32,8192]
def s19_C16 := p9 s19_t.cuts
def s19_K16 := p9 (s19_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : kx0 true s19_R s19_T s19_E s19_t 1 1 31 6 5 32 34636833 1073741823 s19_PM s19_QM s19_C16 s19_K16 := vx0 s19_B (pk0 s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_P : LLN := [[0]]
def s19_d_4 : LLN := [[w0,w1,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : r5 true s19_T 4 s19_d_4 := jx0 (nl := 0) (nx := []) (gx0 s19_P 1 [0]) s19_cfg (r6 true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := r8 s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 8608480383047530316
def s20_R : LN := [0,1,2,3,4]
def s20_E : L3 := [(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : f6 s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List d4 := [(67555025218437360,3,[0,1,4],false),(264913582878960,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_Z_ok : ∀ s ∈ s20_Z, d5 true s20_R s20_T s := mk0 (jq0 (w := 4) s20_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 4) s20_B s0_B s0_L (by decide +kernel)) zNil)
def s20_C : List (Nat × L3) := [(0,[]),(1,[])]
def s20_t : Tabs := (s20_C.map (ck0 true s20_Z),[],[[],[3]],[2,3,6,9,10,12,17,18,20],[4,5,7,11,15,19])
def s20_PM : LN := [4,8,64,512,1024,4096,131072,262144,1048576]
def s20_QM : LN := [16,32,128,2048,32768,524288]
def s20_C16 := p9 s20_t.cuts
def s20_K16 := p9 (s20_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : kx0 true s20_R s20_T s20_E s20_t 2 2 63 9 6 64 285942833483841 18014398509481983 s20_PM s20_QM s20_C16 s20_K16 := vx0 s20_B (pk0 s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_P : LLN := [[0,2,3,4,6,5,1,11,7]]
def s20_d_2 : LLN := [[w0,w1,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : r5 true s20_T 2 s20_d_2 := jx0 (nl := 0) (nx := []) (gx0 s20_P 0 []) s20_cfg (r6 true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := p9 s20_d_2
theorem s20_n_2 : 1 = s20_d_2.length := rfl
def s20_d_3 : LLN := [[w29,w1,w2,w30],[w31,w1,w2,w30],[w8,w0,w1,w30],[w0,w1,w3,w32],[w0,w5,w1,w30],[w33,w0,w1,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : r5 true s20_T 3 s20_d_3 := jx0 (nl := 1) (nx := s20_x_2) (gx0 s20_P 2 [17]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
def s20_x_3 := p9 s20_d_3
theorem s20_n_3 : 6 = s20_d_3.length := rfl
def s20_d_4 : LLN := [[w29,w1,w2,w3,w7],[w31,w1,w2,w3,w7],[w8,w0,w1,w3,w7],[w0,w5,w1,w3,w7],[w0,w1,w2,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : r5 true s20_T 4 s20_d_4 := jx0 (nl := 6) (nx := s20_x_3) (gx0 s20_P 14 [36033208508576545]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := p9 s20_d_4
theorem s20_n_4 : 5 = s20_d_4.length := rfl
def s20_d_5 : LLN := [[w0,w1,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : r5 true s20_T 5 s20_d_5 := jx0 (nl := 5) (nx := s20_x_4) (gx0 s20_P 13 [76992087393057]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := r8 s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 17872807838624577544
def s21_R : LN := [0,1,2,3]
def s21_E : L3 := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : f6 s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List d4 := [(12297829382473034410,3,[2,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ s ∈ s21_Z, d5 true s21_R s21_T s := mk0 (jq0 (w := 1) s21_B s2_B s2_L (by decide +kernel)) zNil
def s21_C : List (Nat × L3) := [(0,[])]
def s21_t : Tabs := (s21_C.map (ck0 true s21_Z),[],[],[3,11,13,14],[1,2,7,8])
def s21_PM : LN := [8,2048,8192,16384]
def s21_QM : LN := [2,4,128,256]
def s21_C16 := p9 s21_t.cuts
def s21_K16 := p9 (s21_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : kx0 true s21_R s21_T s21_E s21_t 1 1 15 4 4 16 4369 65535 s21_PM s21_QM s21_C16 s21_K16 := vx0 s21_B (pk0 s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_P : LLN := [[0]]
def s21_d_3 : LLN := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : r5 true s21_T 3 s21_d_3 := jx0 (nl := 0) (nx := []) (gx0 s21_P 1 [0]) s21_cfg (r6 true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := r8 s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 17583447147272270852
def s22_R : LN := [0,1,2,3]
def s22_E : L3 := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s22_B : f6 s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List d4 := [(6148914691236517205,3,[2,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_Z_ok : ∀ s ∈ s22_Z, d5 true s22_R s22_T s := mk0 (jq0 (w := 0) s22_B s2_B s2_L (by decide +kernel)) zNil
def s22_C : List (Nat × L3) := [(0,[])]
def s22_t : Tabs := (s22_C.map (ck0 true s22_Z),[],[],[2,10,12,14],[0,3,6,8,9])
def s22_PM : LN := [4,1024,4096,16384]
def s22_QM : LN := [1,8,64,256,512]
def s22_C16 := p9 s22_t.cuts
def s22_K16 := p9 (s22_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : kx0 true s22_R s22_T s22_E s22_t 1 1 31 4 5 32 33825 1048575 s22_PM s22_QM s22_C16 s22_K16 := vx0 s22_B (pk0 s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_P : LLN := [[0]]
def s22_d_3 : LLN := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : r5 true s22_T 3 s22_d_3 := jx0 (nl := 0) (nx := []) (gx0 s22_P 1 [0]) s22_cfg (r6 true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := r8 s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 8608392387757549380
def s23_R : LN := [0,1,2,3,4]
def s23_E : L3 := [(0,2,3),(1,0,2),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : f6 s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List d4 := [(17294086455919964160,3,[1,0,4],false),(16557098929935,3,[0,1,3],false),(93823560602965,3,[2,3,1],false),(6148914691236517205,4,[2,3,1,4],false),(67555025218437360,3,[0,1,4],false),(280375465148160,3,[0,1,2],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ s ∈ s23_Z, d5 true s23_R s23_T s := mk0 (jq0 (w := 12) s23_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 0) s23_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 0) s23_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 0) s23_B s11_B s11_L (by decide +kernel)) (mk0 (jq0 (w := 4) s23_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 8) s23_B s2_B s2_L (by decide +kernel)) zNil)))))
def s23_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s23_t : Tabs := (s23_C.map (ck0 true s23_Z),[],[[]],[2,6,8,9,10,13,16,17,18,20,21,22,30],[0,1,4,5,7,11,12,14,15,19])
def s23_PM : LN := [4,64,256,512,1024,8192,65536,131072,262144,1048576,2097152,4194304,1073741824]
def s23_QM : LN := [1,2,16,32,128,2048,4096,16384,32768,524288]
def s23_C16 := p9 s23_t.cuts
def s23_K16 := p9 (s23_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : kx0 true s23_R s23_T s23_E s23_t 6 6 1023 13 10 1024 (ofL [1127000493261825,1127000493261825,1]) (ofL [1152921504606846975,1152921504606846975,1023]) s23_PM s23_QM s23_C16 s23_K16 := vx0 s23_B (pk0 s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_P : LLN := [[0,1,3,4,2,6,7,8,11,9,10,5,12,13,14,15],[16,17]]
def s23_d_4 : LLN := [[w31,w12,w1,w3,w7],[w10,w0,w1,w3,w9],[w11,w0,w1,w2,w9],[w0,w34,w1,w3,w7],[w0,w1,w3,w35],[w10,w0,w1,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : r5 true s23_T 4 s23_d_4 := jx0 (nl := 0) (nx := []) (gx0 s23_P 6 [5136]) s23_cfg (r6 true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := p9 s23_d_4
theorem s23_n_4 : 6 = s23_d_4.length := rfl
def s23_d_5 : LLN := [[w0,w1,w24,w2,w3,w7],[w31,w0,w1,w2,w3,w7],[w0,w1,w25,w3,w7],[w12,w0,w1,w3,w7],[w0,w1,w2,w3,w7,w9],[w16,w0,w1,w2,w3,w7],[w0,w1,w36,w3,w7],[w37,w0,w1,w3,w7],[w0,w1,w3,w7,w38],[w10,w0,w1,w3,w7],[w0,w1,w2,w7,w30],[w11,w0,w1,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : r5 true s23_T 5 s23_d_5 := jx0 (nl := 6) (nx := s23_x_4) (gx0 s23_P 82 [5913561800032509989,653039538961151505,1153204091980745502,1153344822489321792,3459626599791460372,70001]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := p9 s23_d_5
theorem s23_n_5 : 12 = s23_d_5.length := rfl
def s23_d_6 : LLN := [[w0,w1,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : r5 true s23_T 6 s23_d_6 := jx0 (nl := 12) (nx := s23_x_5) (gx0 s23_P 48 [4769877777786757714,12689069177698255122,73378360925552641,439131]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := r8 s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 6584081580927441744
def s24_R : LN := [0,1,2,3,4]
def s24_E : L3 := [(0,4,5),(1,8,10),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : f6 s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List d4 := [(14355442858917939,3,[0,2,4],false),(868082074056920076,3,[3,0,4],false),(57421771435671756,3,[0,2,4],false),(56294136361779,3,[0,2,3],false),(6148914691236517205,4,[1,3,4,2],false),(361700864190383365,3,[1,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ s ∈ s24_Z, d5 true s24_R s24_T s := mk0 (jq0 (w := 0) s24_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 2) s24_B s2_B s2_L (by decide +kernel)) (mk0 (jq0 (w := 2) s24_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 0) s24_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 0) s24_B s11_B s11_L (by decide +kernel)) (mk0 (jq0 (w := 0) s24_B s0_B s0_L (by decide +kernel)) zNil)))))
def s24_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s24_t : Tabs := (s24_C.map (ck0 true s24_Z),[],[[]],[4,6,8,9,11,16,17,18,19,22,24,25,27,28,30],[0,2,3,7,10,23,26,29,31])
def s24_PM : LN := [16,64,256,512,2048,65536,131072,262144,524288,4194304,16777216,33554432,134217728,268435456,1073741824]
def s24_QM : LN := [1,4,8,128,1024,8388608,67108864,536870912,2147483648]
def s24_C16 := p9 s24_t.cuts
def s24_K16 := p9 (s24_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : kx0 true s24_R s24_T s24_E s24_t 6 6 511 15 9 512 (ofL [18049651735527937,144397213884223496,64]) (ofL [1152921504606846975,1152921504606846975,32767]) s24_PM s24_QM s24_C16 s24_K16 := vx0 s24_B (pk0 s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_P : LLN := [[1,0,3,4,2,5,6,8,9,7,11,12,13,14,15,16],[10,17,18,19,20,21,22,23,24,25]]
def s24_d_1 : LLN := [[w39,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_1 : r5 true s24_T 1 s24_d_1 := jx0 (nl := 0) (nx := []) (gx0 s24_P 0 []) s24_cfg (r6 true s24_T 0) rfl rfl (by decide +kernel)
def s24_x_1 := p9 s24_d_1
theorem s24_n_1 : 1 = s24_d_1.length := rfl
def s24_d_2 : LLN := [[w40,w2,w30],[w39,w0,w41],[w39,w42,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : r5 true s24_T 2 s24_d_2 := jx0 (nl := 1) (nx := s24_x_1) (gx0 s24_P 2 [102]) s24_cfg s24_l_1 s24_n_1 rfl (by decide +kernel)
def s24_x_2 := p9 s24_d_2
theorem s24_n_2 : 3 = s24_d_2.length := rfl
def s24_d_3 : LLN := [[w0,w43,w2,w30],[w40,w2,w3,w7],[w0,w2,w41,w30],[w0,w26,w2,w44],[w45,w0,w2,w30],[w39,w0,w26,w2],[w42,w1,w2,w30],[w39,w0,w1,w46],[w0,w1,w47,w46],[w42,w1,w2,w44],[w0,w48,w2,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : r5 true s24_T 3 s24_d_3 := jx0 (nl := 3) (nx := s24_x_2) (gx0 s24_P 7 [125278566]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := p9 s24_d_3
theorem s24_n_3 : 11 = s24_d_3.length := rfl
def s24_d_4 : LLN := [[w0,w1,w2,w49,w30],[w50,w2,w3,w7],[w0,w43,w2,w3,w7],[w0,w2,w41,w3,w7],[w0,w26,w2,w46,w7],[w0,w26,w2,w3,w38],[w0,w26,w2,w30],[w0,w51,w2,w3,w7],[w42,w1,w2,w3,w7],[w0,w1,w2,w46,w30],[w52,w0,w1,w2,w46],[w0,w1,w2,w3,w44],[w42,w1,w2,w46,w7],[w0,w48,w2,w46,w7],[w0,w1,w2,w46,w44],[w53,w0,w1,w2,w46],[w54,w0,w1,w2,w3],[w0,w1,w2,w3,w55],[w39,w0,w1,w2,w3],[w0,w1,w2,w47,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : r5 true s24_T 4 s24_d_4 := jx0 (nl := 11) (nx := s24_x_3) (gx0 s24_P 35 [1663667133793705473,13270730485475739057,12806586637017658547,2]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := p9 s24_d_4
theorem s24_n_4 : 20 = s24_d_4.length := rfl
def s24_d_5 : LLN := [[w0,w24,w2,w3,w7],[w31,w0,w2,w3,w7],[w0,w1,w2,w3,w49,w7],[w0,w1,w2,w3,w7,w56],[w0,w2,w57,w3,w7],[w58,w0,w2,w3,w7],[w0,w26,w2,w3,w7],[w22,w0,w2,w3,w7],[w0,w1,w2,w3,w46,w7],[w0,w1,w2,w46,w7],[w37,w0,w1,w2,w7],[w0,w1,w2,w3,w7,w38],[w0,w1,w2,w3,w38],[w59,w0,w1,w2,w3],[w0,w1,w2,w3,w7,w30],[w0,w1,w2,w3,w30],[w52,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : r5 true s24_T 5 s24_d_5 := jx0 (nl := 20) (nx := s24_x_4) (gx0 s24_P 166 [1230943142543425539,10398818141253997827,1360104684018209760,2389746402495398257,3536416499794907403,174315727628557099,13380195594761435989,360883909804691482,201257612327641248,4711119257805529093,15810752580915605777,12759050967331836449,20]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := p9 s24_d_5
theorem s24_n_5 : 17 = s24_d_5.length := rfl
def s24_d_6 : LLN := [[w0,w1,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : r5 true s24_T 6 s24_d_6 := jx0 (nl := 17) (nx := s24_x_5) (gx0 s24_P 52 [9445019301650183683,12686652316340387875,12703265020239155217,13484247441946576822]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := r8 s24_B s24_l_6 (by decide +kernel)

def stop_T : Nat := 3689347987906996986
def stop_R : LN := [0,1,2,3,4,5]
def stop_E : L3 := [(0,0,1),(1,33,35),(2,0,4),(3,4,12),(4,0,16),(5,3,35)]
set_option maxHeartbeats 0 in
theorem stop_B : f6 stop_T stop_R stop_E = true := by decide +kernel
def stop_Z : List d4 := [(71777214277877760,4,[1,0,4,2],false),(281470681808895,7,[1,3,5,2,0],false),(14757395258967641292,7,[5,3,4,2,0],false),(17361641481138401520,6,[0,4,5,3,1],true),(3674993371882992384,4,[2,5,4,0],false),(3435973836,4,[3,2,4,0],false),(6148914691236517205,7,[3,1,5,2,4],false),(18374966859414961920,6,[1,5,2,4,0],false),(23925738098196565,4,[1,5,4,2],false),(3689348814741910323,5,[3,5,2,4,0],false),(14757395256390660915,7,[1,3,4,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, d5 true stop_R stop_T s := mk0 (jq0 (w := 32) stop_B s1_B s1_L (by decide +kernel)) (mk0 (jq0 (w := 0) stop_B s8_B s8_L (by decide +kernel)) (mk0 (jq0 (w := 2) stop_B s12_B s12_L (by decide +kernel)) (mk0 (jq0 (w := 4) stop_B s13_B s13_L (by decide +kernel)) (mk0 (jq0 (w := 8) stop_B s14_B s14_L (by decide +kernel)) (mk0 (jq0 (w := 2) stop_B s11_B s11_L (by decide +kernel)) (mk0 (jq0 (w := 0) stop_B s16_B s16_L (by decide +kernel)) (mk0 (jq0 (w := 8) stop_B s17_B s17_L (by decide +kernel)) (mk0 (jq0 (w := 0) stop_B s6_B s6_L (by decide +kernel)) (mk0 (jq0 (w := 0) stop_B s19_B s19_L (by decide +kernel)) (mk0 (vz0 (src := 1) (dst := 5) stop_B s12_B s12_L (by decide +kernel)) zNil))))))))))
set_option maxRecDepth 16384 in
def stop_C : List (Nat × L3) := [(0,[]),(1,[(0,0,2)]),(2,[]),(3,[(0,2,4)]),(4,[]),(5,[]),(6,[(0,1,2),(0,0,3)]),(2,[(0,1,3)]),(7,[(0,0,1)]),(1,[(0,0,2),(0,1,3)]),(6,[(0,1,2),(3,0,3)]),(6,[(3,0,3),(3,1,2)]),(6,[(0,1,2),(0,2,3)]),(6,[(0,1,2),(3,2,3)]),(2,[(1,0,3)]),(1,[(3,2,3),(0,0,2)]),(6,[(0,1,2),(0,0,2)]),(6,[(0,1,2),(2,0,2)]),(8,[]),(7,[(1,2,3)]),(1,[(0,1,3)]),(6,[(3,2,3),(1,5,4)]),(3,[(3,1,2)]),(7,[]),(6,[(0,1,2)]),(9,[]),(6,[]),(6,[(0,0,3)]),(3,[]),(1,[]),(6,[(3,0,3)]),(2,[(3,1,3)]),(1,[(3,1,3)]),(6,[(0,2,3)]),(1,[(0,2,3)]),(6,[(3,2,3)]),(10,[]),(1,[(3,2,3)]),(2,[(3,0,3)]),(1,[(0,1,2)]),(1,[(2,1,2)])]
def stop_t : Tabs := (stop_C.map (ck0 true stop_Z),[],[[]],[1,3,4,6,7,13,16,20,22,26,31,33,36,37,38,41,44,52,56,60],[0,10,12,30,34,35,39,40,46,54,55,58])
def stop_PM : LN := [2,8,16,64,128,8192,65536,1048576,4194304,67108864,2147483648,8589934592,68719476736,137438953472,274877906944,2199023255552,17592186044416,4503599627370496,72057594037927936,1152921504606846976]
def stop_QM : LN := [1,1024,4096,1073741824,17179869184,34359738368,549755813888,1099511627776,70368744177664,18014398509481984,36028797018963968,288230376151711744]
def stop_C16 := p9 stop_t.cuts
def stop_K16 := p9 (stop_t.kws.map qv0)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : kx0 true stop_R stop_T stop_E stop_t 41 41 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := vx0 stop_B (pk0 stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_P : LLN := [[0,23,28,2,26,3,24,8,18,29,25,7,10,27,5,6],[4,30,1,20,9,12,33,13,16,42,17,43,21,31,35,32],[41,19,44,45,46,47,48,36,37,11,14,15,22,49,34,50],[38,51,39,52,40]]
def stop_d_5 : LLN := [[w0,w60,w2,w3,w61,w62],[w63,w0,w60,w2,w3,w7],[w0,w60,w64,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : r5 true stop_T 5 stop_d_5 := jx0 (nl := 0) (nx := []) (gx0 stop_P 2 [0]) stop_cfg (r6 true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := p9 stop_d_5
theorem stop_n_5 : 3 = stop_d_5.length := rfl
def stop_d_6 : LLN := [[w65,w0,w60,w2,w3,w7,w62],[w0,w60,w36,w2,w7,w62],[w66,w0,w60,w2,w7,w62],[w0,w60,w67,w2,w3,w7],[w68,w0,w60,w2,w3,w7],[w0,w60,w2,w69,w3,w7],[w70,w0,w60,w2,w3,w7],[w0,w1,w2,w3,w71,w62],[w0,w1,w36,w2,w71,w62],[w0,w1,w2,w3,w72,w62],[w63,w0,w1,w2,w3,w7,w62],[w0,w1,w64,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : r5 true stop_T 6 stop_d_6 := jx0 (nl := 3) (nx := stop_x_5) (gx0 stop_P 151 [5426920269288799068,11191973213271011342,13055402432240491349,3362873608134116789,13838635110288831795,14684845014603662607,15842263814775035221,12686559916265047859,18157115101510896645,13835207625505468528,7782222252174514950,2017860876948736432,4715715476062236]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := p9 stop_d_6
theorem stop_n_6 : 12 = stop_d_6.length := rfl
def stop_d_7 : LLN := [[w0,w60,w2,w3,w7,w62],[w0,w1,w36,w2,w3,w7,w62],[w0,w1,w36,w2,w7,w62],[w66,w0,w1,w2,w7,w62],[w0,w1,w67,w2,w3,w7,w62],[w68,w0,w1,w2,w3,w7,w62],[w0,w1,w2,w69,w3,w7,w62],[w70,w0,w1,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : r5 true stop_T 7 stop_d_7 := jx0 (nl := 12) (nx := stop_x_6) (gx0 stop_P 350 [13405661779156053990,13045931872816954279,8095431813376605015,8863219833810567280,3110581136584098484,653603587637656122,2462925702555548811,5407498309949460619,12889912382665699339,338537107749516466,3317778673461559984,3281717926180880619,3326103909537724848,16223902557620863131,1975723600962302389,1975703009704504171,14245665942937920107,2183223422757483200,12944368887184182196,10381080830989026227,11818505489911200573,648817554376110896,271273856423972316,15862276059511471164,4217622169947480608,1163848451327277882,4648858436808202512,1192646914647208714,12756586787260402137,4802671353572357]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := p9 stop_d_7
theorem stop_n_7 : 8 = stop_d_7.length := rfl
def stop_d_8 : LLN := [[w0,w1,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : r5 true stop_T 8 stop_d_8 := jx0 (nl := 8) (nx := stop_x_7) (gx0 stop_P 31 [14893935429889855460,3009121609448931600,537780399380761]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 9 := r8 stop_B stop_l_8 (by decide +kernel)

def lr_T : Nat := 3689347987906996986
def lr_Z : List d4 := [(23925738098196565,4,[1,5,4,2],false),(1095216660735,4,[1,5,0,2],false),(17294086455919964160,3,[1,5,0],false),(1431655765,3,[3,2,4],false),(71777214277877760,4,[1,0,4,2],false),(281470681743360,4,[1,3,0,2],false),(6148914689804861440,4,[1,3,4,2],false),(264913582878960,5,[0,5,1,3],true),(4919131752989213764,5,[3,5,2,4],false),(1229782938247303441,4,[3,5,2,4],false),(6124988953138320640,5,[1,2,5,4],false),(17361641477348724495,6,[1,2,3,0,4],false),(6148914691236517205,7,[3,1,5,2,4],false),(6148820867675914240,4,[2,3,5,1],true),(17361641481138401520,6,[0,4,5,3,1],true),(3674993371882992384,4,[2,5,4,0],false),(280375465148160,4,[1,5,2,0],false),(281470681808895,7,[1,3,5,2,0],false),(14757395258967641292,7,[5,3,4,2,0],false),(57421771435671756,4,[5,0,4,2],false),(858993459,4,[3,2,4,0],false),(17361376567555522560,4,[0,3,5,1],true),(18374686483949813760,4,[0,2,5,1],true),(14757395256390660915,7,[1,3,4,2,0],false),(13889313184910721216,4,[0,4,3,5],true),(14757226376558555955,7,[5,1,3,2,0],false),(11068046444225730969,7,[5,3,0,2,4],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_Z_ok : ∀ s ∈ lr_Z, d5 true stop_R stop_T s := mk0 (jq0 (w := 0) stop_B s6_B s6_L (by decide +kernel)) (mk0 (jq0 (w := 0) stop_B s6_B s6_L (by decide +kernel)) (mk0 (jq0 (w := 12) stop_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 0) stop_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 32) stop_B s1_B s1_L (by decide +kernel)) (mk0 (jq0 (w := 32) stop_B s5_B s5_L (by decide +kernel)) (mk0 (jq0 (w := 32) stop_B s5_B s5_L (by decide +kernel)) (mk0 (jq0 (w := 4) stop_B s3_B s3_L (by decide +kernel)) (mk0 (jq0 (w := 2) stop_B s10_B s10_L (by decide +kernel)) (mk0 (jq0 (w := 0) stop_B s18_B s18_L (by decide +kernel)) (mk0 (jq0 (w := 8) stop_B s15_B s15_L (by decide +kernel)) (mk0 (vz0 (src := 2) (dst := 5) stop_B s20_B s20_L (by decide +kernel)) (mk0 (jq0 (w := 0) stop_B s16_B s16_L (by decide +kernel)) (mk0 (jq0 (w := 16) stop_B s21_B s21_L (by decide +kernel)) (mk0 (jq0 (w := 4) stop_B s13_B s13_L (by decide +kernel)) (mk0 (jq0 (w := 8) stop_B s14_B s14_L (by decide +kernel)) (mk0 (jq0 (w := 8) stop_B s7_B s7_L (by decide +kernel)) (mk0 (jq0 (w := 0) stop_B s8_B s8_L (by decide +kernel)) (mk0 (jq0 (w := 2) stop_B s12_B s12_L (by decide +kernel)) (mk0 (jq0 (w := 2) stop_B s1_B s1_L (by decide +kernel)) (mk0 (jq0 (w := 0) stop_B s11_B s11_L (by decide +kernel)) (mk0 (jq0 (w := 20) stop_B s22_B s22_L (by decide +kernel)) (mk0 (jq0 (w := 24) stop_B s22_B s22_L (by decide +kernel)) (mk0 (vz0 (src := 1) (dst := 5) stop_B s12_B s12_L (by decide +kernel)) (mk0 (jq0 (w := 6) stop_B s9_B s9_L (by decide +kernel)) (mk0 (vz0 (src := 1) (dst := 4) stop_B s23_B s23_L (by decide +kernel)) (mk0 (vz0 (src := 0) (dst := 1) stop_B s24_B s24_L (by decide +kernel)) zNil))))))))))))))))))))))))))
set_option maxRecDepth 16384 in
def lr_C : List (Nat × L3) := [(0,[(0,0,1)]),(1,[(0,0,1)]),(2,[]),(3,[]),(4,[(1,1,2)]),(5,[]),(6,[]),(7,[]),(8,[(0,0,2)]),(9,[]),(10,[(0,0,2)]),(11,[(1,3,4)]),(12,[(0,0,3),(0,1,2)]),(4,[]),(0,[]),(13,[(0,0,1)]),(1,[]),(14,[(0,2,4)]),(12,[(0,1,2)]),(15,[]),(16,[]),(17,[(1,1,4),(0,5,3)]),(12,[(0,2,3)]),(18,[(1,2,4),(1,0,4)]),(8,[]),(12,[(3,1,2)]),(17,[]),(19,[(1,1,2)]),(17,[(1,3,4)]),(12,[]),(10,[]),(12,[(0,0,3)]),(19,[]),(17,[(0,0,2),(0,1,3)]),(18,[(0,1,3)]),(18,[(1,3,4)]),(18,[]),(20,[]),(17,[(0,1,3),(1,5,4)]),(21,[(3,0,1)]),(21,[]),(22,[(3,0,1)]),(17,[(3,0,2),(0,1,3)]),(17,[(1,3,4),(0,0,2)]),(14,[]),(17,[(0,0,2),(1,1,4)]),(22,[]),(18,[(1,1,4)]),(17,[(1,1,4)]),(18,[(1,2,4)]),(17,[(0,0,2)]),(12,[(0,2,4)]),(18,[(3,0,3)]),(18,[(0,0,3)]),(17,[(0,0,2),(0,2,3)]),(17,[(0,0,2),(0,1,2)]),(23,[]),(18,[(3,0,1)]),(17,[(3,0,2)]),(11,[]),(14,[(1,0,3)]),(12,[(0,0,3),(1,3,4)]),(12,[(0,2,4),(1,5,3)]),(12,[(0,3,4)]),(8,[(0,1,3)]),(24,[]),(25,[]),(26,[]),(18,[(0,1,3),(1,2,3)]),(18,[(1,0,1)]),(12,[(1,3,4)]),(18,[(1,1,2)]),(18,[(1,0,2)])]
def lr_cuts : List CutV := lr_C.map (ck0 true lr_Z)
def lr_cuts16 := p9 lr_cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_cuts_ok : ∀ c ∈ lr_cuts, CutP true stop_R stop_T c := pk0 lr_Z_ok (by decide +kernel)
def lr_ch4s : List Ch4D := [(38,54,20,28),(6,14,15,47),(48,50,18,30),(36,0,4,12),(44,46,38,54),(44,46,38,39),(24,28,29,63),(4,12,44,46),(1,35,38,54),(16,50,24,28),(18,30,23,55),(48,50,38,39),(48,50,26,30),(44,46,38,35),(4,12,1,35),(1,34,38,54),(48,50,49,51),(33,34,38,39),(4,12,5,35),(48,50,22,30),(1,8,24,28),(33,35,3,30),(36,46,15,47),(38,54,22,30),(38,46,15,47),(44,40,56,58),(44,46,15,30),(4,12,45,47),(38,46,45,47),(26,30,27,59),(4,12,13,43),(4,12,13,39),(1,12,5,39),(48,12,13,47),(36,12,13,47),(4,8,24,28),(36,32,33,35),(33,35,38,39),(56,58,26,30),(4,12,13,28),(3,34,38,39),(18,30,31,63),(4,12,9,59),(20,28,21,55),(36,34,38,39),(4,12,44,14),(4,10,11,43),(48,34,38,39),(33,35,49,51),(4,12,24,28),(16,8,24,28),(4,12,20,28),(38,54,52,28),(4,12,44,28),(48,28,29,63),(4,12,5,55),(4,12,60,62),(4,12,44,47),(38,39,37,47),(4,12,13,63),(33,0,4,12),(48,0,4,12),(33,35,37,39),(4,12,6,14),(33,35,41,43),(26,30,15,47),(20,28,29,63),(26,30,31,63),(26,30,23,55)]
def lr_ch4ms := p9 (lr_ch4s.map vg0)
def lr_perms : LLN := [[]]
def lr_MTs_m : LN := [15,16,37,38]
def lr_XTs_m : LN := [0,39,46,54]
def lr_PM_m : LN := [32768,65536,137438953472,274877906944]
def lr_QM_m : LN := [1,549755813888,70368744177664,18014398509481984]
def lr_bp_m : xb0 := (15,16,4369,65535,lr_PM_m,lr_QM_m)
def lr_MTs_f : LN := [1,3,4,5,6,7,9,11,13,15,16,18,20,22,23,24,26,29,31,33,36,37,38,41,44,48,52,56,60,61]
def lr_XTs_f : LN := [0,2,8,10,12,14,28,30,34,35,39,40,43,46,50,51,54,58,63]
def lr_PM_f : LN := [2,8,16,32,64,128,512,2048,8192,32768,65536,262144,1048576,4194304,8388608,16777216,67108864,536870912,2147483648,8589934592,68719476736,137438953472,274877906944,2199023255552,17592186044416,281474976710656,4503599627370496,72057594037927936,1152921504606846976,2305843009213693952]
def lr_QM_f : LN := [1,4,256,1024,4096,16384,268435456,1073741824,17179869184,34359738368,549755813888,1099511627776,8796093022208,70368744177664,1125899906842624,2251799813685248,18014398509481984,288230376151711744,9223372036854775808]
def lr_bp_f : xb0 := (524287,524288,(ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,35184439197824,4398054899728,288230925908574210,36028865738571776,4503608217321472,2048]),(ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1073741823]),lr_PM_f,lr_QM_f)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_cfg : CfgR lr_T stop_T stop_R lr_MTs_m lr_XTs_m lr_bp_m lr_MTs_f lr_XTs_f lr_bp_f lr_ch4s lr_cuts lr_perms 69 142 lr_ch4ms lr_cuts16 := zc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lr_cuts_ok (by decide +kernel) rfl rfl
def lr_P : LLN := [[7,1,6,75,72,83,78,99,2,87,82,113,86,79,4,76],[98,69,105,0,71,95,19,74,12,109,100,106,88,85,73,81],[70,101,104,112,115,77,25,8,91,119,103,20,13,23,97,10],[143,129,144,146,29,142,145,147,93,148,149,117,9,22,67,150],[153,120,121,102,151,152,156,160,161,169,170,171,172,92,162,163],[175,182,188,31,41,157,159,174,176,248,118,164,155,158,173,181],[192,207,211,208,217,246,3,165,166,168,177,178,179,184,186,185],[191,194,203,204,214,213,221,224,206,233,239,240,243,244,249,250],[258,235,116,122,154,89,180,183,189,202,209,212,228,237,238,241],[242,247,245,226,254,259,167,187,198,196,205,216,218,210,222,225],[220,232,252,30,255,301,303,349,193,195,200,227,223,229,251,253],[236,265,269,271,277,307,306,318,327,394,201,260,126,94,351,197],[215,219,230,234,257,261,264,268,272,274,273,281,278,285,291,293],[299,298,310,314,317,319,321,325,322,392,329,353,355,357,231,361],[363,364,369,262,266,267,270,282,279,283,280,190,288,289,295,297],[300,383,302,304,311,313,324,389,391,326,256,35,123,11,341,344],[17,347,350,354,356,358,360,362,365,368,370]]
def lr_d_1_4_0 : LLN := [[w73,w74,w2,w75,w7],[w73,w36,w56,w38,w76],[w77,w60,w36,w56,w38],[w73,w36,w56,w78,w76],[w77,w60,w36,w56,w78],[w73,w36,w79,w2,w56],[w80,w60,w36,w2,w56],[w73,w36,w2,w75,w56],[w81,w60,w36,w2,w56],[w73,w82,w7,w38,w76],[w77,w60,w82,w7,w38],[w73,w79,w2,w82,w7],[w80,w60,w2,w82,w7],[w73,w2,w82,w83,w76],[w84,w60,w2,w83,w76],[w77,w60,w2,w82,w83],[w73,w2,w82,w75,w7],[w81,w60,w2,w82,w7],[w73,w2,w85,w86,w7],[w87,w60,w2,w85,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_4_0 : dx0 1 lr_T 4 lr_d_1_4_0 := vc0 (nl_not := 0) (nl_bin := 0) (next_not := []) (next_bin := []) (nx_not := []) (nx_bin := []) (gx0 lr_P 2 [27499]) lr_cfg (fun _ => qh0 0 lr_T 4) (fun _ => qh0 1 lr_T 3) rfl rfl rfl rfl (by decide +kernel)
def lr_d_1_4_1 : LLN := [[w88,w2,w3,w56,w76],[w89,w60,w3,w56,w78],[w90,w60,w2,w3,w56],[w91,w60,w2,w3,w56],[w0,w60,w2,w92,w7],[w0,w60,w2,w93,w7],[w0,w60,w2,w94,w7],[w95,w0,w60,w71,w62],[w96,w1,w36,w56,w62],[w73,w2,w3,w97,w76],[w60,w98,w2,w3,w56],[w60,w99,w2,w3,w56],[w73,w0,w36,w100,w38],[w73,w0,w36,w67,w61],[w96,w1,w82,w7,w62],[w73,w2,w3,w61,w101],[w102,w96,w1,w36,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_4_1 : dx0 1 lr_T 4 lr_d_1_4_1 := vc0 (nl_not := 0) (nl_bin := 0) (next_not := []) (next_bin := []) (nx_not := []) (nx_bin := []) (gx0 lr_P 8 [700789591293848427]) lr_cfg (fun _ => qh0 0 lr_T 4) (fun _ => qh0 1 lr_T 3) rfl rfl rfl rfl (by decide +kernel)
def lr_d_1_4 : LLN := (lr_d_1_4_0 ++ lr_d_1_4_1)
theorem lr_l_1_4 : dx0 1 lr_T 4 lr_d_1_4 := (kh0 lr_l_1_4_0 lr_l_1_4_1)
def lr_x_1_4 := p9 lr_d_1_4
theorem lr_n_1_4 : 37 = lr_d_1_4.length := rfl
def lr_d_1_5_0 : LLN := [[w73,w0,w25,w3,w71,w62],[w103,w0,w60,w25,w3,w71],[w73,w0,w36,w25,w71,w62],[w104,w0,w60,w25,w71,w62],[w103,w0,w60,w36,w25,w71],[w105,w0,w36,w25,w7,w62],[w103,w0,w106,w36,w25,w7],[w73,w0,w25,w3,w107,w62],[w103,w0,w60,w25,w3,w107],[w73,w0,w108,w25,w107,w62],[w109,w0,w60,w25,w107,w62],[w103,w0,w60,w108,w25,w107],[w110,w0,w108,w25,w7,w62],[w103,w0,w111,w108,w25,w7],[w73,w0,w2,w49,w71,w62],[w103,w0,w60,w2,w49,w71],[w73,w0,w2,w3,w112,w62],[w103,w0,w60,w2,w3,w112],[w73,w2,w75,w3,w49,w7],[w73,w1,w2,w75,w49,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_0 : dx0 1 lr_T 5 lr_d_1_5_0 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 3 [9133675]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_1 : LLN := [[w73,w113,w74,w2,w7,w62],[w73,w0,w2,w114,w7,w62],[w103,w0,w60,w2,w114,w7],[w73,w0,w2,w49,w112,w62],[w103,w0,w60,w2,w49,w112],[w73,w0,w74,w2,w112,w62],[w115,w0,w60,w2,w112,w62],[w103,w0,w60,w74,w2,w112],[w73,w0,w74,w7,w38,w62],[w103,w0,w60,w74,w7,w38],[w73,w0,w74,w67,w2,w7],[w116,w0,w60,w74,w2,w7],[w73,w0,w2,w117,w7,w62],[w103,w0,w60,w2,w117,w7],[w73,w2,w75,w49,w7],[w118,w0,w74,w2,w7,w62],[w103,w0,w119,w74,w2,w7],[w103,w1,w2,w49,w7,w120],[w73,w2,w3,w56,w121,w76],[w77,w60,w2,w3,w56,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_1 : dx0 1 lr_T 5 lr_d_1_5_1 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 8 [39315549543272043]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_2 : LLN := [[w73,w36,w2,w7,w56,w76],[w77,w60,w36,w2,w7,w56],[w73,w2,w3,w56,w38,w76],[w77,w60,w2,w3,w56,w38],[w73,w79,w2,w3,w7,w56],[w80,w60,w2,w3,w7,w56],[w103,w1,w36,w56,w38,w76],[w77,w1,w36,w56,w38,w62],[w122,w1,w2,w3,w56,w62],[w73,w0,w36,w56,w38,w62],[w103,w0,w60,w36,w56,w38],[w73,w0,w2,w123,w56,w62],[w103,w0,w60,w2,w123,w56],[w73,w2,w75,w3,w7,w56],[w81,w60,w2,w3,w7,w56],[w124,w60,w2,w3,w7,w56],[w103,w0,w1,w36,w125,w38],[w126,w0,w1,w2,w7,w62],[w103,w0,w1,w2,w7,w127],[w128,w1,w2,w3,w56,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_2 : dx0 1 lr_T 5 lr_d_1_5_2 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 19 [4358706759169047901,1052517486216641867,4]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_3 : LLN := [[w103,w1,w2,w3,w56,w120],[w73,w1,w36,w2,w56,w76],[w77,w60,w1,w36,w2,w56],[w73,w1,w79,w2,w3,w56],[w80,w60,w1,w2,w3,w56],[w73,w2,w129,w3,w56,w76],[w77,w60,w2,w129,w3,w56],[w73,w2,w3,w56,w130,w76],[w77,w60,w2,w3,w56,w130],[w73,w60,w36,w2,w56,w76],[w73,w36,w2,w56,w76],[w77,w60,w36,w2,w56],[w73,w131,w2,w3,w56,w76],[w77,w60,w131,w2,w3,w56],[w73,w2,w3,w56,w78,w76],[w77,w60,w2,w3,w56,w78],[w73,w79,w2,w3,w56],[w80,w60,w2,w3,w56],[w132,w60,w2,w3,w56],[w103,w1,w36,w56,w78,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_3 : dx0 1 lr_T 5 lr_d_1_5_3 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 44 [12955387982558479300,10177075691104558040,14471811761487729439,5094612367976384691,5434502432212317421]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_4 : LLN := [[w77,w1,w36,w56,w78,w62],[w80,w1,w36,w2,w56,w62],[w103,w133,w2,w3,w56,w76],[w77,w133,w2,w3,w56,w62],[w134,w1,w2,w3,w56,w76],[w77,w1,w2,w3,w56,w135],[w103,w1,w3,w56,w136,w76],[w77,w1,w3,w56,w136,w62],[w103,w1,w3,w56,w137,w76],[w77,w1,w3,w56,w137,w62],[w138,w1,w36,w2,w56,w62],[w103,w1,w113,w36,w2,w56],[w73,w1,w2,w75,w3,w56],[w81,w60,w1,w2,w3,w56],[w124,w60,w1,w2,w3,w56],[w73,w113,w36,w2,w56,w62],[w138,w60,w36,w2,w56,w62],[w103,w60,w113,w36,w2,w56],[w73,w0,w2,w139,w56,w62],[w103,w0,w60,w2,w139,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_4 : dx0 1 lr_T 5 lr_d_1_5_4 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 9 [14178534514392231309,3]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_5 : LLN := [[w73,w0,w2,w3,w83,w62],[w103,w0,w60,w2,w3,w83],[w73,w0,w36,w2,w83,w62],[w104,w0,w60,w2,w83,w62],[w103,w0,w60,w36,w2,w83],[w73,w0,w36,w56,w78,w62],[w103,w0,w60,w36,w56,w78],[w73,w0,w36,w67,w2,w56],[w116,w0,w60,w36,w2,w56],[w73,w0,w2,w140,w56,w62],[w103,w0,w60,w2,w140,w56],[w73,w2,w75,w3,w56],[w81,w60,w2,w3,w56],[w124,w60,w2,w3,w56],[w105,w0,w36,w2,w56,w62],[w103,w0,w106,w36,w2,w56],[w103,w0,w1,w36,w125,w78],[w81,w1,w36,w2,w56,w62],[w126,w0,w1,w2,w56,w62],[w103,w0,w1,w2,w56,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_5 : dx0 1 lr_T 5 lr_d_1_5_5 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 35 [13649069526946179900,3407184036579523837,3115297921574398779,62840361029036859,637365]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_6 : LLN := [[w134,w1,w2,w3,w56,w120],[w128,w1,w2,w3,w56,w135],[w103,w1,w2,w141,w56,w142],[w103,w0,w1,w56,w136,w142],[w73,w1,w2,w82,w7,w76],[w77,w60,w1,w2,w82,w7],[w73,w60,w2,w82,w7,w76],[w73,w2,w82,w7,w76],[w84,w60,w2,w82,w7,w76],[w77,w60,w2,w82,w7],[w73,w0,w36,w7,w38,w76],[w77,w0,w60,w36,w7,w38],[w73,w0,w36,w79,w2,w7],[w80,w0,w60,w36,w2,w7],[w143,w0,w36,w7,w38,w62],[w103,w0,w144,w36,w7,w38],[w103,w1,w82,w7,w38,w76],[w77,w1,w82,w7,w38,w62],[w80,w1,w2,w82,w7,w62],[w84,w1,w2,w83,w62,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_6 : dx0 1 lr_T 5 lr_d_1_5_6 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 36 [1102445724689256671,18214439431764398329,18018704659443116976,15352627785002192801,1104953085319288060,11]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_7 : LLN := [[w103,w1,w2,w82,w83,w76],[w77,w1,w2,w82,w83,w62],[w138,w1,w2,w82,w7,w62],[w103,w1,w113,w2,w82,w7],[w73,w113,w2,w82,w7,w62],[w138,w60,w2,w82,w7,w62],[w103,w60,w113,w2,w82,w7],[w73,w0,w2,w145,w7,w62],[w103,w0,w60,w2,w145,w7],[w73,w0,w2,w146,w71,w62],[w103,w0,w60,w2,w146,w71],[w73,w0,w147,w2,w69,w7],[w148,w0,w60,w2,w69,w7],[w73,w0,w2,w86,w69,w7],[w87,w0,w60,w2,w69,w7],[w73,w0,w67,w2,w3,w71],[w116,w0,w60,w2,w3,w71],[w73,w0,w36,w38,w30,w62],[w104,w0,w60,w38,w30,w62],[w103,w0,w60,w36,w38,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_7 : dx0 1 lr_T 5 lr_d_1_5_7 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 11 [13113689829345468245,1989739]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_8 : LLN := [[w73,w0,w2,w82,w71,w62],[w84,w0,w60,w2,w71,w62],[w103,w0,w60,w2,w82,w71],[w73,w0,w82,w7,w38,w62],[w103,w0,w60,w82,w7,w38],[w73,w0,w67,w2,w82,w7],[w116,w0,w60,w2,w82,w7],[w73,w0,w2,w82,w83,w62],[w84,w0,w60,w2,w83,w62],[w103,w0,w60,w2,w82,w83],[w73,w0,w2,w86,w71,w62],[w87,w0,w60,w2,w71,w62],[w103,w0,w60,w2,w86,w71],[w73,w0,w149,w2,w86,w7],[w87,w0,w60,w149,w2,w7],[w73,w0,w36,w71,w38,w62],[w104,w0,w60,w71,w38,w62],[w103,w0,w60,w36,w71,w38],[w73,w0,w36,w67,w2,w71],[w104,w0,w60,w67,w2,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_8 : dx0 1 lr_T 5 lr_d_1_5_8 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 20 [1365205936708044474,3441014989082553148,482137833312407806]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_9 : LLN := [[w116,w0,w60,w36,w2,w71],[w73,w60,w36,w2,w85,w7],[w104,w60,w2,w85,w7],[w73,w0,w36,w2,w75,w7],[w81,w0,w60,w36,w2,w7],[w73,w0,w2,w3,w38,w150],[w73,w0,w2,w151,w7,w62],[w103,w0,w60,w2,w151,w7],[w105,w0,w2,w82,w7,w62],[w103,w0,w106,w2,w82,w7],[w81,w1,w2,w82,w7,w62],[w84,w0,w152,w2,w7,w62],[w84,w0,w1,w2,w7,w153],[w154,w0,w2,w82,w7,w62],[w103,w0,w155,w2,w82,w7],[w105,w0,w36,w7,w38,w62],[w103,w0,w106,w36,w7,w38],[w105,w0,w36,w67,w2,w7],[w116,w0,w106,w36,w2,w7],[w63,w0,w60,w25,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_9 : dx0 1 lr_T 5 lr_d_1_5_9 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 20 [1038966705320061803,14127706268385635164,7394754764709]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_10 : LLN := [[w156,w0,w60,w2,w3,w7],[w157,w1,w36,w25,w7,w62],[w156,w0,w60,w25,w3,w7],[w157,w1,w108,w25,w7,w62],[w158,w0,w60,w2,w3,w7],[w68,w60,w113,w2,w49,w7],[w68,w0,w60,w74,w2,w7],[w68,w0,w60,w49,w7,w38],[w158,w0,w60,w2,w49,w7],[w68,w0,w60,w3,w56,w38],[w95,w0,w1,w36,w56,w62],[w89,w60,w1,w2,w3,w56],[w65,w60,w2,w3,w56,w76],[w65,w73,w2,w3,w56,w76],[w159,w73,w2,w3,w56,w76],[w89,w60,w2,w3,w56],[w160,w60,w2,w3,w56],[w89,w1,w3,w56,w78,w62],[w90,w1,w2,w3,w56,w62],[w161,w1,w2,w3,w56,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_10 : dx0 1 lr_T 5 lr_d_1_5_10 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 31 [13767340695808088939,2273063581247292441,4842197597210002225,5777842404428032875]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_11 : LLN := [[w161,w60,w2,w3,w56,w62],[w68,w60,w113,w2,w3,w56],[w70,w60,w113,w2,w3,w56],[w68,w0,w60,w36,w2,w56],[w88,w0,w2,w3,w56,w62],[w68,w0,w60,w3,w56,w78],[w63,w0,w60,w2,w3,w56],[w162,w1,w2,w83,w62],[w157,w1,w36,w2,w56,w62],[w162,w1,w36,w56,w78,w62],[w163,w0,w1,w36,w56,w62],[w91,w1,w2,w3,w56,w62],[w90,w0,w60,w2,w3,w7],[w63,w0,w60,w129,w3,w7],[w164,w0,w60,w2,w3,w7],[w70,w60,w165,w2,w7],[w70,w0,w60,w2,w166],[w167,w0,w60,w2,w3,w7],[w70,w0,w60,w2,w71],[w63,w0,w60,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_11 : dx0 1 lr_T 5 lr_d_1_5_11 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 40 [14534527436901785412,11236755669275175347,1229753962772519983,1086571136410535019,3042065]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_12 : LLN := [[w63,w0,w60,w36,w2,w7],[w63,w0,w60,w36,w7],[w68,w0,w60,w2,w82,w7],[w0,w60,w2,w71,w168],[w169,w0,w60,w2,w71],[w73,w0,w36,w170,w38,w62],[w95,w0,w60,w36,w7,w62],[w103,w0,w60,w36,w171,w38],[w65,w0,w60,w36,w67,w7],[w65,w73,w0,w36,w67,w7],[w68,w0,w60,w3,w38,w30],[w70,w0,w60,w2,w38,w30],[w63,w0,w60,w3,w7,w38],[w172,w0,w60,w2,w3,w7],[w173,w0,w60,w2,w3,w7],[w174,w0,w60,w2,w3,w7],[w91,w0,w60,w2,w3,w7],[w157,w1,w2,w82,w7,w62],[w95,w0,w1,w82,w7,w62],[w175,w0,w1,w82,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_12 : dx0 1 lr_T 5 lr_d_1_5_12 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 37 [7720790332798317777,13976295506577135280,13165646536109313551,13167451964498625990,10707883774457]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_13 : LLN := [[w95,w0,w1,w71,w62],[w0,w157,w1,w2,w71,w62],[w0,w1,w2,w176,w7,w62],[w73,w0,w25,w3,w61,w62],[w73,w0,w2,w3,w177,w62],[w73,w0,w25,w3,w177,w62],[w73,w0,w2,w49,w61,w62],[w73,w0,w2,w3,w97,w62],[w73,w178,w2,w3,w7,w76],[w73,w0,w2,w3,w61,w76],[w0,w60,w98,w2,w3,w7],[w0,w60,w99,w2,w3,w7],[w143,w0,w2,w3,w179,w62],[w73,w0,w2,w3,w61,w62],[w73,w0,w36,w2,w61,w62],[w73,w0,w36,w2,w7,w100],[w73,w0,w2,w3,w100,w38],[w65,w0,w60,w67,w3,w61],[w73,w0,w67,w2,w3,w61],[w65,w73,w0,w67,w3,w61]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_13 : dx0 1 lr_T 5 lr_d_1_5_13 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 18 [11212605042042622175,7715211654929182751,5907631729104864047]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
def lr_d_1_5_14 : LLN := [[w116,w0,w60,w2,w3,w72],[w0,w96,w1,w36,w7,w62],[w73,w0,w2,w3,w180,w62],[w73,w0,w2,w3,w181,w61],[w73,w0,w2,w3,w182,w62],[w66,w102,w1,w36,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_5_14 : dx0 1 lr_T 5 lr_d_1_5_14 := vc0 (nl_not := 0) (nl_bin := 37) (next_not := []) (next_bin := lr_d_1_4) (nx_not := []) (nx_bin := lr_x_1_4) (gx0 lr_P 12 [3406144082308889391,23577625360008191]) lr_cfg (fun _ => qh0 0 lr_T 5) (fun _ => lr_l_1_4) rfl lr_n_1_4 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def lr_d_1_5 : LLN := (((lr_d_1_5_0 ++ (lr_d_1_5_1 ++ lr_d_1_5_2)) ++ ((lr_d_1_5_3 ++ lr_d_1_5_4) ++ (lr_d_1_5_5 ++ lr_d_1_5_6))) ++ (((lr_d_1_5_7 ++ lr_d_1_5_8) ++ (lr_d_1_5_9 ++ lr_d_1_5_10)) ++ ((lr_d_1_5_11 ++ lr_d_1_5_12) ++ (lr_d_1_5_13 ++ lr_d_1_5_14))))
set_option maxRecDepth 16384 in
theorem lr_l_1_5 : dx0 1 lr_T 5 lr_d_1_5 := (kh0 (kh0 (kh0 lr_l_1_5_0 (kh0 lr_l_1_5_1 lr_l_1_5_2)) (kh0 (kh0 lr_l_1_5_3 lr_l_1_5_4) (kh0 lr_l_1_5_5 lr_l_1_5_6))) (kh0 (kh0 (kh0 lr_l_1_5_7 lr_l_1_5_8) (kh0 lr_l_1_5_9 lr_l_1_5_10)) (kh0 (kh0 lr_l_1_5_11 lr_l_1_5_12) (kh0 lr_l_1_5_13 lr_l_1_5_14))))
def lr_x_1_5 := p9 lr_d_1_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_1_5 : 286 = lr_d_1_5.length := by decide +kernel
def lr_d_1_6_0 : LLN := [[w73,w0,w1,w36,w25,w7,w62],[w103,w0,w60,w1,w36,w25,w7],[w73,w0,w1,w67,w25,w3,w7],[w73,w0,w1,w2,w108,w7,w62],[w103,w0,w60,w1,w2,w108,w7],[w73,w0,w36,w25,w3,w7,w62],[w104,w0,w60,w25,w3,w7,w62],[w103,w0,w60,w36,w25,w3,w7],[w73,w0,w60,w36,w25,w7,w62],[w73,w0,w36,w25,w7,w62],[w104,w0,w60,w36,w25,w7,w62],[w103,w0,w60,w36,w25,w7,w62],[w103,w0,w60,w36,w25,w7],[w73,w0,w67,w25,w3,w7],[w73,w0,w60,w2,w108,w7,w62],[w73,w0,w2,w108,w7,w62],[w103,w0,w60,w2,w108,w7],[w73,w0,w2,w183,w3,w7],[w184,w0,w60,w2,w3,w7],[w185,w0,w60,w2,w25,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_0 : dx0 1 lr_T 6 lr_d_1_6_0 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 84 [15470827001191574801,12806187648246975253,13164445120421343265,10024529748720665793,2169343365543932187,5497799391942547642,16263699039433395739,4907633985660721328,7740391563885222683]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_1 : LLN := [[w103,w0,w1,w25,w3,w71,w62],[w104,w0,w1,w25,w71,w62],[w103,w0,w1,w36,w25,w71,w62],[w103,w0,w1,w36,w25,w7,w186],[w187,w0,w1,w36,w25,w7,w62],[w109,w0,w1,w2,w107,w62],[w73,w0,w1,w108,w25,w7,w62],[w103,w0,w60,w1,w108,w25,w7],[w73,w0,w1,w183,w25,w3,w7],[w184,w0,w60,w1,w25,w3,w7],[w185,w0,w60,w1,w25,w3,w7],[w73,w0,w25,w3,w7,w121,w62],[w103,w0,w60,w25,w3,w7,w121],[w73,w0,w108,w25,w3,w7,w62],[w109,w0,w60,w25,w3,w7,w62],[w103,w0,w60,w108,w25,w3,w7],[w73,w0,w60,w108,w25,w7,w62],[w73,w0,w108,w25,w7,w62],[w109,w0,w60,w108,w25,w7,w62],[w103,w0,w60,w108,w25,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_1 : dx0 1 lr_T 6 lr_d_1_6_1 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 60 [13642812649083985233,2159967333832806731,13426726079034929525,12928480531204346132,13334892741661901046,102352397923365304]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_2 : LLN := [[w103,w0,w60,w108,w25,w7],[w73,w0,w183,w25,w3,w7],[w184,w0,w60,w25,w3,w7],[w185,w0,w60,w25,w3,w7],[w103,w0,w1,w25,w3,w107,w62],[w109,w0,w1,w25,w107,w62],[w103,w0,w1,w108,w25,w107,w62],[w103,w0,w1,w108,w25,w7,w188],[w189,w0,w1,w108,w25,w7,w62],[w103,w1,w25,w3,w190,w7,w62],[w73,w0,w36,w2,w49,w7,w62],[w104,w0,w60,w2,w49,w7,w62],[w103,w0,w60,w36,w2,w49,w7],[w73,w0,w74,w2,w3,w7,w62],[w115,w0,w60,w2,w3,w7,w62],[w103,w0,w60,w74,w2,w3,w7],[w73,w0,w67,w2,w3,w49,w7],[w116,w0,w60,w2,w3,w49,w7],[w191,w0,w60,w2,w3,w7],[w103,w0,w1,w2,w49,w71,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_2 : dx0 1 lr_T 6 lr_d_1_6_2 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 101 [1968342163061649793,1995922643293955211,15334494133055865963,5866815013860012721,11598264501473752079,17992214254816547147,13479233290983544093,10500740026507397304,1975733004105462319,1636698618164392441,13763245838021500401,61821093919568098]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_3 : LLN := [[w103,w0,w1,w2,w3,w112,w62],[w103,w1,w113,w2,w49,w7,w62],[w103,w1,w113,w2,w49,w7],[w73,w0,w1,w74,w2,w7,w62],[w103,w0,w60,w1,w74,w2,w7],[w73,w0,w1,w67,w2,w49,w7],[w116,w0,w60,w1,w2,w49,w7],[w73,w113,w2,w49,w7,w62],[w103,w60,w113,w2,w49,w7],[w73,w0,w2,w129,w49,w7,w62],[w103,w0,w60,w2,w129,w49,w7],[w73,w0,w2,w49,w7,w121,w62],[w103,w0,w60,w2,w49,w7,w121],[w73,w0,w74,w2,w49,w7,w62],[w115,w0,w60,w2,w49,w7,w62],[w103,w0,w60,w74,w2,w49,w7],[w73,w0,w60,w74,w2,w7,w62],[w73,w0,w74,w2,w7,w62],[w115,w0,w60,w74,w2,w7,w62],[w103,w0,w60,w74,w2,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_3 : dx0 1 lr_T 6 lr_d_1_6_3 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 67 [1006867092051009361,10507168200336930817,17371584644102840768,2253435200075668588,12900764250984870724,10037452580880083766,1296772310433391809,97680059138]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_4 : LLN := [[w103,w0,w60,w74,w2,w7],[w73,w0,w2,w49,w7,w38,w62],[w103,w0,w60,w2,w49,w7,w38],[w73,w0,w67,w2,w49,w7],[w116,w0,w60,w2,w49,w7],[w191,w0,w60,w2,w49,w7],[w103,w0,w1,w2,w49,w112,w62],[w115,w0,w1,w2,w7,w112,w62],[w115,w0,w1,w2,w112,w62],[w103,w0,w1,w74,w2,w112,w62],[w103,w0,w1,w74,w2,w7,w192],[w193,w0,w1,w74,w2,w7,w62],[w115,w0,w1,w74,w7,w38,w62],[w103,w0,w1,w74,w7,w38,w62],[w116,w0,w1,w74,w2,w7,w62],[w103,w0,w1,w2,w117,w7,w62],[w194,w0,w1,w2,w49,w7,w62],[w103,w0,w1,w2,w49,w7,w195],[w116,w1,w2,w75,w49,w7,w62],[w81,w1,w2,w75,w49,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_4 : dx0 1 lr_T 6 lr_d_1_6_4 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 94 [16484810456577782145,8019820156121243888,2253005652898094908,12948676947146749005,3671015197532806982,4263549037719310097,6141673000160678251,1103834782763385778,13424959672629328318,1382334953081139737,14137929232251356447,13]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_5 : LLN := [[w103,w1,w2,w75,w49,w7,w62],[w73,w1,w2,w3,w7,w56,w76],[w77,w60,w1,w2,w3,w7,w56],[w73,w60,w2,w3,w7,w56,w76],[w73,w2,w3,w7,w56,w76],[w77,w60,w2,w3,w7,w56],[w103,w1,w36,w2,w7,w56,w76],[w77,w1,w36,w2,w7,w56,w62],[w103,w1,w2,w3,w56,w38,w76],[w77,w1,w2,w3,w56,w38,w62],[w80,w1,w2,w3,w7,w56,w62],[w138,w1,w2,w3,w7,w56,w62],[w103,w1,w113,w2,w3,w7,w56],[w73,w113,w2,w3,w7,w56,w62],[w138,w60,w2,w3,w7,w56,w62],[w103,w60,w113,w2,w3,w7,w56],[w73,w0,w2,w3,w56,w121,w62],[w103,w0,w60,w2,w3,w56,w121],[w73,w0,w2,w3,w7,w130,w62],[w103,w0,w60,w2,w3,w7,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_5 : dx0 1 lr_T 6 lr_d_1_6_5 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 66 [15132692204212696113,7057861395030429549,3786167449304580043,4825058633744899460,13195312971057511503,18065001469844410116,273962305611059469,692234243994750047]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_6 : LLN := [[w73,w0,w36,w2,w7,w56,w62],[w103,w0,w60,w36,w2,w7,w56],[w73,w0,w2,w3,w56,w38,w62],[w103,w0,w60,w2,w3,w56,w38],[w73,w0,w131,w2,w3,w7,w62],[w103,w0,w60,w131,w2,w3,w7],[w73,w0,w67,w2,w3,w7,w56],[w116,w0,w60,w2,w3,w7,w56],[w185,w0,w60,w2,w3,w7,w56],[w104,w0,w1,w36,w56,w38,w62],[w103,w0,w1,w36,w56,w38,w62],[w103,w0,w1,w36,w2,w7,w125],[w103,w0,w1,w2,w123,w56,w62],[w103,w0,w1,w2,w3,w125,w38],[w194,w0,w1,w2,w3,w56,w62],[w103,w0,w1,w2,w3,w56,w195],[w81,w1,w2,w3,w7,w56,w62],[w124,w1,w2,w3,w7,w56,w62],[w103,w5,w1,w2,w3,w56,w76],[w77,w5,w1,w2,w3,w56,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_6 : dx0 1 lr_T 6 lr_d_1_6_6 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 55 [4580641509939082783,3428146364623574002,2157273592052147189,17667465143377410822,1192254746232402389,4673564311050141500,28304789557984847]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_7 : LLN := [[w103,w196,w1,w2,w3,w56,w76],[w77,w196,w1,w2,w3,w56,w62],[w73,w1,w2,w3,w56,w62,w76],[w103,w60,w1,w2,w3,w56,w76],[w77,w60,w1,w2,w3,w56,w62],[w73,w1,w2,w3,w56,w76],[w77,w60,w1,w2,w3,w56,w76],[w77,w60,w1,w2,w3,w56],[w73,w2,w3,w56,w62,w76],[w103,w60,w2,w3,w56,w76],[w77,w60,w2,w3,w56,w62],[w73,w60,w2,w3,w56,w76],[w73,w2,w3,w56,w76],[w77,w60,w2,w3,w56,w76],[w77,w60,w2,w3,w56],[w143,w1,w2,w3,w56,w62,w76],[w103,w144,w1,w2,w3,w56,w76],[w77,w144,w1,w2,w3,w56,w62],[w143,w2,w3,w56,w62,w76],[w103,w144,w2,w3,w56,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_7 : dx0 1 lr_T 6 lr_d_1_6_7 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 193 [448883334102524144,2447191147956323024,4111975773189390137,7065872997309957736,4704079225884992031,4847046670891624692,17502180061489595156,3759172272243356456,3417621205324925135,1942255610602335078,4334988095097103302,3562136678241054815,2951057609680235324,4846634285443056387,4840152385335541208,11814000031176229622,40579935809933099,9299357377432721809,4691111511044]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_8 : LLN := [[w77,w144,w2,w3,w56,w62],[w103,w1,w36,w2,w56,w76],[w77,w1,w36,w2,w56,w62],[w103,w1,w131,w2,w3,w56,w76],[w77,w1,w131,w2,w3,w56,w62],[w103,w1,w2,w3,w56,w78,w76],[w77,w1,w2,w3,w56,w78,w62],[w116,w1,w2,w3,w56,w62,w76],[w103,w1,w67,w2,w3,w56,w76],[w77,w1,w67,w2,w3,w56,w62],[w80,w1,w2,w3,w56,w62,w76],[w103,w1,w79,w2,w3,w56,w76],[w77,w1,w79,w2,w3,w56,w62],[w80,w1,w79,w2,w3,w56,w62],[w80,w1,w2,w3,w56,w62],[w103,w1,w79,w2,w3,w56,w62],[w132,w1,w2,w3,w56,w62],[w103,w1,w2,w3,w125,w56,w76],[w77,w1,w2,w3,w125,w56,w62],[w103,w1,w2,w3,w141,w56,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_8 : dx0 1 lr_T 6 lr_d_1_6_8 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 104 [148403942979547924,5443514409764814908,11814006420565902652,4554703863230459708,8511238487083365372,35813528848778995,377110722256978692,2376705981333951472,32576123197670145,1215755662538072287,2879120735334690842,14890778631]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_9 : LLN := [[w77,w1,w2,w3,w141,w56,w62],[w138,w1,w2,w3,w56,w62],[w103,w1,w113,w2,w3,w56,w62],[w103,w1,w113,w2,w3,w56],[w73,w0,w1,w36,w2,w56,w62],[w103,w0,w60,w1,w36,w2,w56],[w73,w0,w1,w67,w2,w3,w56],[w116,w0,w60,w1,w2,w3,w56],[w185,w0,w60,w1,w2,w3,w56],[w73,w113,w2,w3,w56,w62],[w138,w60,w2,w3,w56,w62],[w103,w60,w113,w2,w3,w56],[w73,w0,w2,w129,w3,w56,w62],[w103,w0,w60,w2,w129,w3,w56],[w73,w0,w2,w3,w56,w130,w62],[w103,w0,w60,w2,w3,w56,w130],[w73,w0,w36,w2,w3,w56,w62],[w104,w0,w60,w2,w3,w56,w62],[w103,w0,w60,w36,w2,w3,w56],[w73,w0,w60,w36,w2,w56,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_9 : dx0 1 lr_T 6 lr_d_1_6_9 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 99 [381391038448333825,5024048401096969712,17357993059346866072,1585426603513737587,14767466190940509798,4918880500785897532,7404214615528894865,17956983061912089590,13309648986351554373,14513754369841890248,126385302541556]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_10 : LLN := [[w73,w0,w36,w2,w56,w62],[w104,w0,w60,w36,w2,w56,w62],[w103,w0,w60,w36,w2,w56,w62],[w103,w0,w60,w36,w2,w56],[w73,w0,w131,w2,w3,w56,w62],[w103,w0,w60,w131,w2,w3,w56],[w73,w0,w2,w3,w56,w78,w62],[w103,w0,w60,w2,w3,w56,w78],[w73,w0,w67,w2,w3,w56],[w116,w0,w60,w2,w3,w56],[w73,w0,w2,w197,w3,w56,w62],[w103,w0,w60,w2,w197,w3,w56],[w185,w0,w60,w2,w3,w56],[w103,w0,w1,w2,w3,w83,w62],[w104,w0,w1,w2,w83,w62],[w103,w0,w1,w36,w2,w83,w62],[w103,w0,w1,w36,w2,w56,w186],[w187,w0,w1,w36,w2,w56,w62],[w104,w0,w1,w36,w56,w78,w62],[w103,w0,w1,w36,w56,w78,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_10 : dx0 1 lr_T 6 lr_d_1_6_10 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 128 [5694225322266954572,13164061032561637554,9316887770342749123,11741417282312402609,503947821288758815,2261922046381913695,2181008050808452862,4930099290426265483,3140074663270368413,5552422956077862673,6186561550339304251,17992941905200175023,11214794049818696565,8205447607021705464,4544424158371634947,89121275]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_11 : LLN := [[w116,w0,w1,w36,w2,w56,w62],[w103,w0,w1,w36,w2,w125,w56],[w103,w0,w133,w2,w3,w56,w62],[w103,w0,w1,w2,w140,w56,w62],[w103,w0,w1,w2,w3,w125,w78],[w134,w0,w1,w2,w3,w56,w62],[w103,w0,w1,w2,w3,w56,w135],[w134,w0,w1,w2,w3,w56,w135],[w116,w1,w2,w75,w3,w56,w62],[w81,w1,w67,w2,w3,w56,w62],[w81,w1,w2,w75,w3,w56,w62],[w81,w1,w2,w3,w56,w62],[w103,w1,w2,w75,w3,w56,w62],[w116,w0,w1,w2,w3,w125,w56],[w124,w1,w2,w3,w56,w62],[w103,w1,w2,w3,w190,w56,w62],[w185,w0,w1,w2,w3,w125,w56],[w103,w1,w2,w3,w125,w141,w56],[w103,w0,w1,w3,w125,w56,w136],[w103,w0,w1,w3,w56,w136,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_11 : dx0 1 lr_T 6 lr_d_1_6_11 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 89 [382730827683939568,4409436299460002801,1004589165201700175,17316585830196596485,14827033255051244682,14582538995346965819,8205377905886306555,4276571665439159221,5410439108199321823,294406360870361999]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_12 : LLN := [[w103,w0,w1,w2,w125,w56,w142],[w73,w0,w1,w36,w2,w7,w76],[w77,w0,w60,w1,w36,w2,w7],[w73,w0,w1,w79,w2,w3,w7],[w80,w0,w60,w1,w2,w3,w7],[w73,w0,w2,w129,w3,w7,w76],[w77,w0,w60,w2,w129,w3,w7],[w73,w0,w2,w3,w7,w121,w76],[w77,w0,w60,w2,w3,w7,w121],[w73,w0,w60,w36,w2,w7,w76],[w73,w0,w36,w2,w7,w76],[w77,w0,w60,w36,w2,w7],[w73,w0,w2,w3,w7,w38,w76],[w77,w0,w60,w2,w3,w7,w38],[w73,w0,w79,w2,w3,w7],[w80,w0,w60,w2,w3,w7],[w132,w0,w60,w2,w3,w7],[w143,w0,w1,w36,w2,w7,w62],[w103,w0,w144,w1,w36,w2,w7],[w143,w0,w2,w198,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_12 : dx0 1 lr_T 6 lr_d_1_6_12 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 93 [12616622815894812913,11845308417488946170,10352723290558574388,5510147876330369788,10365308020240817996,9798228218279891166,4609709800833371212,12650404592673806578,16787362702194566283,18185329263244947265,13146534258361103464,4275875112841032371,19051]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_13 : LLN := [[w103,w0,w144,w2,w198,w3,w7],[w143,w0,w2,w3,w7,w199,w62],[w103,w0,w144,w2,w3,w7,w199],[w143,w0,w144,w36,w2,w7,w62],[w143,w0,w36,w2,w7,w62],[w103,w0,w144,w36,w2,w7],[w143,w0,w2,w3,w7,w38,w62],[w103,w0,w144,w2,w3,w7,w38],[w84,w1,w2,w82,w7,w62,w76],[w103,w1,w2,w82,w7,w76],[w77,w1,w2,w82,w7,w62],[w103,w0,w1,w36,w7,w38,w76],[w77,w0,w1,w36,w7,w38,w62],[w80,w0,w1,w36,w2,w7,w62],[w122,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w2,w3,w7,w200],[w73,w0,w2,w3,w7,w32,w62],[w103,w0,w60,w2,w3,w7,w32],[w201,w0,w1,w36,w2,w7,w62],[w73,w0,w5,w36,w2,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_13 : dx0 1 lr_T 6 lr_d_1_6_13 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 64 [5513551495983055267,12213661111124752910,62779901160150274,12646565131711783007,18124730837462526604,10950255215385443759,18086332773495152971,1215761614320300415,2997]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_14 : LLN := [[w103,w0,w5,w60,w36,w2,w7],[w104,w0,w5,w1,w2,w71,w62],[w73,w0,w2,w3,w7,w202,w62],[w103,w0,w60,w2,w3,w7,w202],[w203,w0,w26,w1,w2,w7,w62],[w138,w0,w1,w36,w2,w7,w62],[w103,w0,w1,w113,w36,w2,w7],[w73,w0,w1,w2,w139,w7,w62],[w103,w0,w60,w1,w2,w139,w7],[w87,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w2,w86,w3,w7],[w73,w0,w1,w2,w3,w71,w62],[w103,w0,w60,w1,w2,w3,w71],[w73,w0,w1,w2,w82,w7,w62],[w103,w0,w60,w1,w2,w82,w7],[w87,w0,w1,w36,w2,w7,w62],[w103,w0,w1,w36,w2,w86,w7],[w73,w0,w1,w36,w2,w71,w62],[w104,w0,w60,w1,w2,w71,w62],[w103,w0,w60,w1,w36,w2,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_14 : dx0 1 lr_T 6 lr_d_1_6_14 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 28 [3023727075047885745,17355584428701961791,1640816297248420250,39788]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_15 : LLN := [[w73,w0,w1,w36,w7,w38,w62],[w103,w0,w60,w1,w36,w7,w38],[w73,w0,w1,w36,w67,w2,w7],[w116,w0,w60,w1,w36,w2,w7],[w73,w0,w1,w2,w123,w7,w62],[w103,w0,w60,w1,w2,w123,w7],[w73,w0,w1,w2,w75,w3,w7],[w81,w0,w60,w1,w2,w3,w7],[w73,w0,w1,w2,w204,w7,w62],[w103,w0,w60,w1,w2,w204,w7],[w124,w0,w60,w1,w2,w3,w7],[w73,w0,w113,w36,w2,w7,w62],[w138,w0,w60,w36,w2,w7,w62],[w103,w0,w60,w113,w36,w2,w7],[w73,w0,w2,w3,w7,w205,w62],[w103,w0,w60,w2,w3,w7,w205],[w201,w0,w60,w36,w2,w7,w62],[w73,w0,w206,w36,w2,w7,w62],[w103,w0,w206,w60,w36,w2,w7],[w73,w0,w67,w129,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_15 : dx0 1 lr_T 6 lr_d_1_6_15 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 38 [15056678699765170418,14754098383019645071,17387314034522413052,2251549060934660381,1873708104513]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_16 : LLN := [[w73,w0,w60,w2,w139,w7,w62],[w73,w0,w2,w139,w7,w62],[w103,w0,w60,w2,w139,w7],[w185,w0,w60,w2,w129,w3,w7],[w73,w165,w2,w3,w7,w62],[w103,w60,w165,w2,w3,w7],[w73,w0,w207,w3,w7,w62],[w103,w0,w60,w207,w3,w7],[w73,w0,w2,w3,w7,w166,w62],[w103,w0,w60,w2,w3,w7,w166],[w73,w0,w2,w3,w166,w62],[w103,w0,w60,w2,w3,w166],[w73,w0,w36,w2,w146,w7,w62],[w103,w0,w60,w36,w2,w146,w7],[w73,w0,w147,w2,w3,w7,w62],[w148,w0,w60,w2,w3,w7,w62],[w103,w0,w60,w147,w2,w3,w7],[w73,w0,w67,w2,w3,w146,w7],[w116,w0,w60,w2,w3,w146,w7],[w73,w0,w2,w69,w146,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_16 : dx0 1 lr_T 6 lr_d_1_6_16 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 101 [16265318444836788401,2157706570790701985,17830278281810960162,13015937391891547933,16615782295636351048,9334584455943261089,1780711975423488433,17777011205780840934,7781168609084483357,2440727381664866783,1222933396582570806,1240735275]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_17 : LLN := [[w73,w0,w36,w2,w7,w121,w62],[w103,w0,w60,w36,w2,w7,w121],[w73,w0,w208,w2,w3,w7,w62],[w103,w0,w60,w208,w2,w3,w7],[w73,w0,w67,w2,w3,w7,w121],[w116,w0,w60,w2,w3,w7,w121],[w185,w0,w60,w2,w3,w7,w121],[w73,w0,w2,w82,w3,w7,w62],[w84,w0,w60,w2,w3,w7,w62],[w103,w0,w60,w2,w82,w3,w7],[w73,w0,w2,w86,w3,w7,w62],[w87,w0,w60,w2,w3,w7,w62],[w103,w0,w60,w2,w86,w3,w7],[w73,w0,w2,w3,w7,w71,w62],[w103,w0,w60,w2,w3,w7,w71],[w73,w0,w60,w2,w3,w71,w62],[w73,w0,w2,w3,w71,w62],[w103,w0,w60,w2,w3,w71],[w209,w0,w60,w2,w3,w7],[w73,w0,w36,w3,w7,w38,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_17 : dx0 1 lr_T 6 lr_d_1_6_17 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 74 [14053685726341609418,1951458435005101756,1953216581525028731,15099342079422838212,12158113683928494330,6685345117385097564,5378461097000574813,11332943138565110801,153218507322445]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_18 : LLN := [[w104,w0,w60,w3,w7,w38,w62],[w103,w0,w60,w36,w3,w7,w38],[w73,w0,w36,w67,w2,w3,w7],[w104,w0,w60,w67,w2,w3,w7],[w116,w0,w60,w36,w2,w3,w7],[w73,w0,w36,w2,w7,w30,w62],[w104,w0,w60,w2,w7,w30,w62],[w103,w0,w60,w36,w2,w7,w30],[w73,w0,w60,w36,w2,w69,w7],[w104,w0,w60,w2,w69,w7],[w185,w0,w60,w36,w2,w7],[w73,w0,w36,w2,w82,w7,w62],[w104,w0,w60,w2,w82,w7,w62],[w84,w0,w60,w36,w2,w7,w62],[w103,w0,w60,w36,w2,w82,w7],[w73,w0,w60,w2,w82,w7,w62],[w73,w0,w2,w82,w7,w62],[w84,w0,w60,w2,w82,w7,w62],[w103,w0,w60,w2,w82,w7,w62],[w103,w0,w60,w2,w82,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_18 : dx0 1 lr_T 6 lr_d_1_6_18 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 115 [17922759774544065984,11486983575040133963,12029367242188391877,12879287145910235499,1251081965241527091,5578832328461609787,10050902268250385259,17427359367227920155,16626005373127650165,16221386458900696048,8645255746871938191,3593775682030619724,8787573660018976949,12718692117191987307,43905145046309878]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_19 : LLN := [[w73,w0,w36,w2,w86,w7,w62],[w87,w0,w60,w36,w2,w7,w62],[w103,w0,w60,w36,w2,w86,w7],[w73,w0,w36,w2,w7,w71,w62],[w104,w0,w60,w2,w7,w71,w62],[w103,w0,w60,w36,w2,w7,w71],[w73,w0,w60,w36,w2,w71,w62],[w73,w0,w36,w2,w71,w62],[w104,w0,w60,w2,w71,w62],[w103,w0,w60,w36,w2,w71],[w73,w0,w60,w149,w36,w2,w7],[w209,w0,w60,w36,w2,w7],[w104,w0,w60,w149,w2,w7],[w73,w0,w60,w36,w7,w38,w62],[w73,w0,w36,w7,w38,w62],[w104,w0,w60,w36,w7,w38,w62],[w103,w0,w60,w36,w7,w38,w62],[w103,w0,w60,w36,w7,w38],[w73,w0,w36,w67,w2,w7,w62],[w116,w0,w60,w36,w2,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_19 : dx0 1 lr_T 6 lr_d_1_6_19 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 129 [13793396129984426463,1988894074052222458,11461199513532088412,13769960932991148474,2159933043327170519,16115762084757265412,14672665989531554177,17711012593746450453,7717656326409522571,1255293862579225055,7740560149599447867,7740382000194480973,7763063256329710395,2159492592858512235,17416896485264558904,2157254462253146072,9331724603350801480,1968912510460097985,11139087]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_20 : LLN := [[w103,w0,w60,w36,w67,w2,w7],[w73,w0,w60,w36,w67,w2,w7],[w73,w0,w36,w67,w2,w7],[w104,w0,w60,w36,w67,w2,w7],[w116,w0,w60,w36,w67,w2,w7],[w116,w0,w60,w36,w2,w7],[w73,w0,w2,w3,w210,w7],[w211,w0,w60,w2,w3,w7],[w73,w0,w2,w3,w38,w30,w62],[w103,w0,w60,w2,w3,w38,w30],[w73,w0,w60,w2,w123,w7,w62],[w73,w0,w2,w123,w7,w62],[w103,w0,w60,w2,w123,w7],[w185,w0,w60,w2,w3,w7,w38],[w73,w0,w2,w3,w7,w195],[w194,w0,w60,w2,w3,w7],[w73,w0,w2,w3,w7,w212,w62],[w103,w0,w60,w2,w3,w7,w212],[w73,w0,w67,w2,w3,w7,w213],[w116,w0,w60,w2,w3,w7,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_20 : dx0 1 lr_T 6 lr_d_1_6_20 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 102 [15850614265359752986,2159673173674162815,1273286601613187844,5700223549256183659,16335040407150391732,12804492064749367728,11517949836237320882,1952505784039906814,10061518458551026143,13132489854983188865,13000586695182024609,3391644887089955256,12806107880540778939,3357408433]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_21 : LLN := [[w73,w0,w67,w2,w3,w7,w214],[w116,w0,w60,w2,w3,w7,w214],[w73,w0,w2,w75,w3,w7],[w81,w0,w60,w2,w3,w7],[w73,w0,w67,w2,w3,w215,w7],[w116,w0,w60,w2,w3,w215,w7],[w73,w0,w67,w2,w3,w7,w212],[w116,w0,w60,w2,w3,w7,w212],[w73,w0,w67,w2,w3,w7,w30],[w116,w0,w60,w2,w3,w7,w30],[w73,w0,w60,w2,w204,w7,w62],[w73,w0,w2,w204,w7,w62],[w103,w0,w60,w2,w204,w7],[w73,w0,w216,w2,w3,w7,w62],[w103,w0,w60,w216,w2,w3,w7],[w73,w0,w2,w3,w7,w150],[w217,w0,w60,w2,w3,w7],[w73,w0,w2,w3,w7,w218,w62],[w103,w0,w60,w2,w3,w7,w218],[w124,w0,w60,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_21 : dx0 1 lr_T 6 lr_d_1_6_21 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 103 [8020101425009036100,17586794849519290366,4670466239701103538,14180546512871095903,1016462429427275205,1016462332793029003,2173984372023477066,9358217429417557852,17489763423164042749,6641451509534904333,13601631455416369612,13361978826648775874,1715]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_22 : LLN := [[w185,w0,w60,w2,w3,w219,w7],[w73,w0,w220,w2,w3,w7,w62],[w203,w0,w60,w2,w3,w7,w62],[w103,w0,w60,w220,w2,w3,w7],[w73,w0,w221,w2,w3,w7,w62],[w103,w0,w60,w221,w2,w3,w7],[w84,w0,w1,w3,w7,w38,w62],[w104,w0,w1,w2,w71,w62],[w116,w0,w1,w2,w3,w71,w62],[w116,w0,w1,w2,w3,w7,w186],[w104,w0,w1,w38,w30,w62],[w103,w0,w1,w36,w38,w30,w62],[w203,w0,w1,w36,w2,w7,w62],[w84,w0,w1,w2,w7,w71,w62],[w84,w0,w1,w2,w71,w62],[w103,w0,w1,w2,w82,w71,w62],[w103,w0,w1,w2,w82,w7,w186],[w187,w0,w1,w2,w82,w7,w62],[w104,w0,w1,w82,w7,w38,w62],[w84,w0,w1,w36,w7,w38,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_22 : dx0 1 lr_T 6 lr_d_1_6_22 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 82 [3688924968101179871,6125935998896642843,5457285280295111589,5430200723859877947,698842694760050988,6684753286379879323,13809462093377488332,17878719443356219832,133331804542388657,637519]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_23 : LLN := [[w84,w0,w1,w82,w7,w38,w62],[w103,w0,w1,w82,w7,w38,w62],[w116,w0,w1,w2,w82,w7,w62],[w84,w0,w1,w2,w7,w83,w62],[w84,w0,w1,w2,w83,w62],[w103,w0,w1,w2,w82,w83,w62],[w103,w0,w1,w2,w82,w7,w222],[w223,w0,w1,w2,w82,w7,w62],[w104,w0,w1,w2,w224,w62],[w103,w0,w1,w2,w7,w71,w186],[w187,w0,w1,w2,w7,w71,w62],[w104,w0,w1,w71,w38,w62],[w103,w0,w1,w36,w71,w38,w62],[w103,w0,w1,w2,w71,w186],[w187,w0,w1,w2,w71,w62],[w104,w0,w1,w67,w2,w71,w62],[w116,w0,w1,w36,w2,w71,w62],[w104,w1,w2,w85,w7,w62],[w104,w0,w1,w2,w225,w62],[w105,w0,w1,w36,w2,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_23 : dx0 1 lr_T 6 lr_d_1_6_23 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 122 [17442506894133293100,4836286239575080729,17562276312520614111,17655151053896016925,13382340305990517261,5899605131140223241,12879267655279573424,3214167954874324307,11181357183490699323,12245335846072298571,9433270497635347611,13381690007837859659,17663696017790311337,12017104800724940217,11913493420807314367,235]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_24 : LLN := [[w103,w0,w106,w1,w36,w2,w7],[w105,w0,w106,w36,w2,w7,w62],[w105,w0,w36,w2,w7,w62],[w103,w0,w106,w36,w2,w7],[w103,w0,w1,w36,w7,w38,w186],[w187,w0,w1,w36,w7,w38,w62],[w116,w0,w1,w36,w2,w7,w186],[w81,w0,w1,w36,w2,w7,w62],[w103,w0,w1,w2,w3,w38,w150],[w103,w0,w1,w2,w151,w7,w62],[w128,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w2,w3,w7,w120],[w203,w0,w1,w2,w69,w7,w62],[w65,w0,w1,w25,w3,w7,w62],[w226,w0,w1,w2,w3,w7,w62],[w68,w0,w60,w1,w25,w3,w7],[w227,w0,w60,w1,w2,w3,w7],[w65,w0,w60,w25,w3,w7,w62],[w226,w0,w60,w2,w3,w7,w62],[w65,w73,w0,w25,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_24 : dx0 1 lr_T 6 lr_d_1_6_24 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 57 [17922567022607343089,2160157183036036381,16079291002993503668,4980411306188845649,12884446303576252315,4562004641891459341,1297680035762070769,5239254129571807521]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_25 : LLN := [[w226,w73,w0,w2,w3,w7,w62],[w68,w0,w60,w25,w3,w7],[w227,w0,w60,w2,w3,w7],[w70,w0,w60,w2,w25,w3,w7],[w103,w0,w228,w36,w25,w7,w62],[w63,w0,w1,w25,w3,w7,w62],[w156,w0,w1,w2,w3,w7,w62],[w226,w0,w1,w25,w3,w7,w62],[w227,w0,w60,w1,w25,w3,w7],[w70,w0,w60,w1,w25,w3,w7],[w226,w0,w60,w25,w3,w7,w62],[w229,w0,w60,w25,w3,w7,w62],[w226,w73,w0,w25,w3,w7,w62],[w229,w73,w0,w25,w3,w7,w62],[w227,w0,w60,w25,w3,w7],[w70,w0,w60,w25,w3,w7],[w103,w0,w228,w108,w25,w7,w62],[w156,w0,w1,w25,w3,w7,w62],[w68,w0,w60,w2,w3,w49,w7],[w70,w0,w60,w2,w49,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_25 : dx0 1 lr_T 6 lr_d_1_6_25 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 79 [2175673015351188985,1959940066028624667,14923639898385357619,1327173367498666067,1781372163750491156,3535590806207213963,6111105086446119723,12982517750907859251,694]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_26 : LLN := [[w230,w0,w60,w2,w3,w7],[w158,w0,w1,w2,w3,w7,w62],[w65,w0,w1,w2,w49,w7,w62],[w68,w0,w60,w1,w2,w49,w7],[w65,w0,w60,w2,w49,w7,w62],[w65,w73,w0,w2,w49,w7,w62],[w68,w0,w60,w2,w49,w7],[w230,w0,w60,w2,w49,w7],[w103,w0,w228,w74,w2,w7,w62],[w68,w0,w1,w74,w2,w7,w62],[w68,w0,w1,w49,w7,w38,w62],[w158,w0,w1,w2,w49,w7,w62],[w159,w73,w0,w2,w3,w7,w62],[w68,w0,w60,w2,w3,w7,w56],[w70,w0,w60,w2,w3,w7,w56],[w68,w0,w1,w3,w56,w38,w62],[w68,w0,w1,w2,w3,w7,w125],[w70,w0,w1,w2,w3,w7,w125],[w103,w228,w2,w3,w56,w76],[w103,w1,w2,w231,w3,w56,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_26 : dx0 1 lr_T 6 lr_d_1_6_26 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 71 [17489364313326031089,13299656645423768861,2158128909983985992,12876287287664340933,18181558504776231746,3106139008914673606,4937030528526421803,9055007656340]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_27 : LLN := [[w103,w1,w2,w3,w56,w232,w76],[w77,w233,w2,w3,w56,w62],[w89,w1,w2,w3,w56,w62],[w77,w1,w2,w234,w3,w56,w62],[w160,w1,w2,w3,w56,w62],[w77,w1,w2,w3,w56,w232,w62],[w65,w0,w1,w2,w3,w56,w62],[w68,w0,w60,w1,w2,w3,w56],[w70,w0,w60,w1,w2,w3,w56],[w65,w0,w60,w2,w3,w56,w62],[w229,w0,w60,w2,w3,w56,w62],[w65,w73,w0,w2,w3,w56,w62],[w229,w73,w0,w2,w3,w56,w62],[w159,w73,w0,w2,w3,w56,w62],[w68,w0,w60,w2,w3,w56],[w70,w0,w60,w2,w3,w56],[w162,w1,w2,w3,w56,w62],[w162,w1,w36,w2,w56,w62],[w103,w0,w228,w36,w2,w56,w62],[w68,w0,w1,w36,w2,w56,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_27 : dx0 1 lr_T 6 lr_d_1_6_27 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 137 [11044031433646215391,3508035498225569596,4837133688430117551,17511699547224552252,1229518931169080748,17961411964172308587,12954808019900406045,12624461329907813272,17378254195811884597,3128666808122290448,12953396171094864572,4275952230474695615,12953396308535832635,2158268186265444179,62189547177159735]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_28 : LLN := [[w68,w0,w1,w3,w56,w78,w62],[w63,w0,w1,w2,w3,w56,w62],[w68,w0,w1,w2,w3,w125,w56],[w70,w0,w1,w2,w3,w125,w56],[w89,w0,w60,w1,w2,w3,w7],[w65,w0,w60,w2,w3,w7,w76],[w65,w73,w0,w2,w3,w7,w76],[w89,w0,w60,w2,w3,w7],[w160,w0,w60,w2,w3,w7],[w235,w0,w1,w2,w3,w7,w62],[w235,w0,w144,w2,w3,w7,w62],[w235,w143,w0,w2,w3,w7,w62],[w90,w0,w1,w2,w3,w7,w62],[w68,w0,w5,w60,w2,w3,w7],[w236,w0,w1,w2,w3,w7,w62],[w236,w0,w1,w3,w7,w62],[w70,w0,w26,w60,w2,w7],[w161,w0,w1,w2,w3,w7,w62],[w65,w0,w1,w36,w2,w7,w62],[w73,w0,w60,w36,w2,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_28 : dx0 1 lr_T 6 lr_d_1_6_28 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 75 [1579901473800544735,10156779390518369201,1943509474407423476,18208866696343105844,15644925727564675626,2501385298001322675,1542234364759842290,1635231034965824955,6659657550087131377,1198834]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_29 : LLN := [[w68,w0,w60,w1,w36,w2,w7],[w65,w0,w1,w3,w7,w38,w62],[w237,w0,w1,w2,w3,w7,w62],[w68,w0,w60,w1,w3,w7,w38],[w238,w0,w60,w1,w2,w3,w7],[w63,w0,w60,w1,w2,w3,w7],[w161,w0,w60,w2,w3,w7,w62],[w68,w0,w60,w113,w2,w3,w7],[w70,w0,w60,w113,w2,w3,w7],[w65,w0,w60,w2,w3,w7,w62],[w68,w0,w206,w60,w2,w3,w7],[w65,w73,w0,w2,w3,w7,w62],[w68,w0,w60,w2,w3,w7],[w70,w0,w60,w2,w129,w3,w7],[w236,w0,w60,w2,w3,w7,w62],[w236,w0,w60,w3,w7,w62],[w70,w0,w239,w60,w2,w7],[w68,w0,w60,w2,w3,w146,w7],[w70,w0,w60,w2,w3,w7],[w68,w0,w60,w2,w3,w7,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_29 : dx0 1 lr_T 6 lr_d_1_6_29 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 75 [1246598874904251169,1316932476137567951,3569969721033748756,1486587213187854771,7716952356124249418,5292256522084093713,3535590940806700078,11655188011]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_30 : LLN := [[w70,w0,w60,w2,w3,w7,w121],[w73,w0,w36,w2,w240,w7,w62],[w0,w60,w2,w3,w7,w168],[w169,w0,w60,w2,w3,w7],[w70,w0,w60,w36,w2,w7],[w65,w0,w60,w36,w2,w7,w62],[w73,w0,w241,w36,w2,w7,w62],[w73,w0,w36,w2,w242,w7,w62],[w65,w73,w0,w36,w2,w7,w62],[w73,w0,w36,w2,w7,w170,w62],[w0,w60,w36,w2,w7,w168],[w103,w0,w243,w60,w36,w2,w7],[w169,w0,w60,w36,w2,w7],[w68,w0,w60,w36,w2,w7],[w103,w0,w60,w36,w2,w7,w171],[w244,w0,w60,w2,w3,w7],[w65,w0,w60,w3,w7,w38,w62],[w237,w0,w60,w2,w3,w7,w62],[w65,w73,w0,w3,w7,w38,w62],[w73,w0,w2,w3,w170,w38,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_30 : dx0 1 lr_T 6 lr_d_1_6_30 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 92 [2722063899935075100,7740313581193987523,932498771033545820,6685345113292672619,729012186923523858,12799757048077991819,2722056642420392934,17709251809431171691,2160156725076568093,10024096996220934920,1315529046724096433,3034862725897919988]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_31 : LLN := [[w237,w73,w0,w2,w3,w7,w62],[w68,w0,w60,w3,w7,w38],[w70,w0,w60,w2,w3,w7,w38],[w103,w0,w60,w2,w3,w171,w38],[w238,w0,w60,w2,w3,w7],[w68,w0,w60,w67,w2,w3,w7],[w68,w0,w60,w67,w3,w7],[w70,w0,w60,w67,w2,w3,w7],[w65,w0,w60,w67,w2,w3,w7],[w65,w0,w60,w67,w3,w7],[w229,w0,w60,w67,w2,w3,w7],[w65,w73,w0,w67,w2,w3,w7],[w65,w73,w0,w67,w3,w7],[w229,w73,w0,w67,w2,w3,w7],[w245,w0,w60,w67,w2,w3,w7],[w68,w116,w0,w60,w2,w3,w7],[w245,w116,w0,w60,w2,w3,w7],[w245,w0,w60,w2,w3,w7],[w246,w0,w60,w2,w3,w7,w62],[w246,w73,w0,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_31 : dx0 1 lr_T 6 lr_d_1_6_31 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 88 [18209673471502291423,6637155747382923206,4377441025801450947,11678312334789554561,2399490906439490481,16069049175800527643,13015930187263394721,4907615303606000625,12895672564508571828,1569139893645160724,139]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_32 : LLN := [[w246,w0,w2,w3,w7,w62],[w68,w0,w60,w2,w3,w7,w30],[w70,w0,w60,w2,w7,w30],[w247,w0,w60,w2,w3,w7],[w63,w0,w60,w2,w3,w7,w62],[w70,w0,w60,w2,w69,w7],[w65,w0,w60,w2,w69,w3,w7],[w229,w0,w60,w2,w69,w7],[w63,w0,w60,w2,w69,w3,w7],[w63,w185,w0,w60,w2,w3,w7],[w63,w0,w60,w2,w3,w7],[w248,w0,w2,w3,w7,w62],[w249,w73,w0,w2,w3,w7,w62],[w70,w0,w1,w2,w71,w62],[w63,w0,w1,w2,w3,w7,w62],[w63,w0,w1,w36,w2,w7,w62],[w63,w0,w1,w36,w7,w62],[w162,w1,w2,w82,w7,w62],[w103,w0,w228,w2,w82,w7,w62],[w68,w0,w1,w2,w82,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_32 : dx0 1 lr_T 6 lr_d_1_6_32 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 118 [16857919267401839025,16087351423888593137,11944076945594370433,1568066320523661076,4840877477793305195,4391919007615892331,8205342428882718541,1020930349920417470,14218105183095440058,2158868120183365542,6155288658918375911,1005759551109085991,2157805092932661190,8]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_33 : LLN := [[w0,w162,w1,w2,w71,w62],[w66,w104,w0,w1,w71,w62],[w0,w1,w2,w71,w62,w168],[w169,w0,w1,w2,w71,w62],[w0,w157,w1,w36,w2,w7,w62],[w95,w0,w1,w36,w7,w62],[w103,w0,w228,w36,w7,w38,w62],[w103,w0,w1,w36,w171,w38,w62],[w68,w0,w1,w3,w38,w30,w62],[w70,w0,w1,w2,w38,w30,w62],[w63,w0,w1,w3,w7,w38,w62],[w172,w0,w1,w2,w3,w7,w62],[w173,w0,w1,w2,w3,w7,w62],[w174,w0,w1,w2,w3,w7,w62],[w91,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w250,w2,w7,w62],[w103,w0,w1,w251,w2,w56,w62],[w73,w0,w1,w2,w3,w61,w62],[w65,w0,w1,w2,w3,w61,w62],[w103,w0,w60,w1,w2,w3,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_33 : dx0 1 lr_T 6 lr_d_1_6_33 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 91 [3216981573336275797,7806244851505976501,6130812114628517370,2158001034522707280,17551055500413624312,17334881789394254365,13381463188864435741,1004780227813514740,18212169638631699190,3222358475379415069,3238877039721717232,294396566032211916,148417]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_34 : LLN := [[w68,w0,w60,w1,w2,w3,w72],[w73,w0,w60,w2,w3,w61,w62],[w65,w0,w60,w2,w3,w61,w62],[w73,w0,w252,w2,w3,w7,w62],[w73,w0,w178,w2,w3,w7,w62],[w65,w73,w0,w2,w3,w61,w62],[w73,w0,w2,w3,w7,w61,w62],[w73,w0,w2,w3,w61,w62],[w73,w0,w2,w253,w7,w62],[w73,w0,w2,w254,w3,w7],[w73,w0,w255,w2,w3,w7,w62],[w73,w0,w256,w2,w3,w7,w62],[w73,w0,w2,w3,w7,w100],[w103,w0,w60,w257,w2,w3,w7],[w103,w0,w60,w2,w3,w72],[w68,w0,w60,w257,w2,w3,w7],[w68,w0,w60,w2,w3,w72],[w70,w0,w60,w2,w231,w3,w7],[w103,w0,w60,w251,w2,w7],[w103,w0,w60,w258,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_34 : dx0 1 lr_T 6 lr_d_1_6_34 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 88 [5240116146570392098,13009660302580158943,17695169776832880120,16120949298880809245,13376218157604008097,16612486762885932568,10063889241335771569,16077402851809762804,11608952403115504033,2175954583186977410,4734439255052827834,531956312859]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
def lr_d_1_6_35 : LLN := [[w70,w0,w60,w2,w259,w7],[w70,w0,w60,w258,w2,w3,w7],[w70,w0,w60,w2,w260,w3,w7],[w104,w102,w1,w2,w3,w62],[w66,w261,w0,w1,w36,w62],[w104,w102,w1,w36,w2,w62],[w103,w0,w60,w36,w2,w7],[w116,w0,w1,w2,w3,w72,w62],[w103,w0,w1,w2,w262,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_6_35 : dx0 1 lr_T 6 lr_d_1_6_35 := vc0 (nl_not := 0) (nl_bin := 286) (next_not := []) (next_bin := lr_d_1_5) (nx_not := []) (nx_bin := lr_x_1_5) (gx0 lr_P 80 [1221243236814888369,13023214974803169131,6035867603925946371,6102442730065345595,361875343473877471,13381237979412908881,1975699334456163156,16098712742039133004,77661216]) lr_cfg (fun _ => qh0 0 lr_T 6) (fun _ => lr_l_1_5) rfl lr_n_1_5 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def lr_d_1_6 : LLN := (((((lr_d_1_6_0 ++ lr_d_1_6_1) ++ (lr_d_1_6_2 ++ lr_d_1_6_3)) ++ ((lr_d_1_6_4 ++ lr_d_1_6_5) ++ (lr_d_1_6_6 ++ (lr_d_1_6_7 ++ lr_d_1_6_8)))) ++ (((lr_d_1_6_9 ++ lr_d_1_6_10) ++ (lr_d_1_6_11 ++ lr_d_1_6_12)) ++ ((lr_d_1_6_13 ++ lr_d_1_6_14) ++ (lr_d_1_6_15 ++ (lr_d_1_6_16 ++ lr_d_1_6_17))))) ++ ((((lr_d_1_6_18 ++ lr_d_1_6_19) ++ (lr_d_1_6_20 ++ lr_d_1_6_21)) ++ ((lr_d_1_6_22 ++ lr_d_1_6_23) ++ (lr_d_1_6_24 ++ (lr_d_1_6_25 ++ lr_d_1_6_26)))) ++ (((lr_d_1_6_27 ++ lr_d_1_6_28) ++ (lr_d_1_6_29 ++ lr_d_1_6_30)) ++ ((lr_d_1_6_31 ++ lr_d_1_6_32) ++ (lr_d_1_6_33 ++ (lr_d_1_6_34 ++ lr_d_1_6_35))))))
set_option maxRecDepth 16384 in
theorem lr_l_1_6 : dx0 1 lr_T 6 lr_d_1_6 := (kh0 (kh0 (kh0 (kh0 (kh0 lr_l_1_6_0 lr_l_1_6_1) (kh0 lr_l_1_6_2 lr_l_1_6_3)) (kh0 (kh0 lr_l_1_6_4 lr_l_1_6_5) (kh0 lr_l_1_6_6 (kh0 lr_l_1_6_7 lr_l_1_6_8)))) (kh0 (kh0 (kh0 lr_l_1_6_9 lr_l_1_6_10) (kh0 lr_l_1_6_11 lr_l_1_6_12)) (kh0 (kh0 lr_l_1_6_13 lr_l_1_6_14) (kh0 lr_l_1_6_15 (kh0 lr_l_1_6_16 lr_l_1_6_17))))) (kh0 (kh0 (kh0 (kh0 lr_l_1_6_18 lr_l_1_6_19) (kh0 lr_l_1_6_20 lr_l_1_6_21)) (kh0 (kh0 lr_l_1_6_22 lr_l_1_6_23) (kh0 lr_l_1_6_24 (kh0 lr_l_1_6_25 lr_l_1_6_26)))) (kh0 (kh0 (kh0 lr_l_1_6_27 lr_l_1_6_28) (kh0 lr_l_1_6_29 lr_l_1_6_30)) (kh0 (kh0 lr_l_1_6_31 lr_l_1_6_32) (kh0 lr_l_1_6_33 (kh0 lr_l_1_6_34 lr_l_1_6_35))))))
def lr_x_1_6 := p9 lr_d_1_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_1_6 : 709 = lr_d_1_6.length := by decide +kernel
def lr_d_1_7_0 : LLN := [[w103,w0,w5,w1,w25,w3,w7,w62],[w73,w0,w1,w2,w25,w3,w7,w62],[w103,w0,w60,w1,w2,w25,w3,w7],[w73,w0,w60,w2,w25,w3,w7,w62],[w73,w0,w2,w25,w3,w7,w62],[w103,w0,w60,w2,w25,w3,w7,w62],[w103,w0,w60,w2,w25,w3,w7],[w104,w0,w1,w25,w3,w7,w62],[w103,w0,w1,w36,w25,w3,w7,w62],[w104,w0,w1,w36,w25,w7,w62],[w103,w0,w1,w36,w25,w7,w62],[w103,w0,w1,w67,w25,w3,w7,w62],[w109,w0,w1,w2,w3,w7,w62],[w109,w0,w1,w2,w108,w7,w62],[w103,w0,w1,w2,w108,w7,w62],[w184,w0,w1,w2,w3,w7,w62],[w185,w0,w1,w2,w25,w3,w7,w62],[w103,w0,w263,w1,w25,w3,w7,w62],[w103,w0,w26,w1,w25,w3,w7,w62],[w73,w0,w1,w25,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_0 : dx0 1 lr_T 7 lr_d_1_7_0 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 380 [3310347134158209296,14688449329706590407,10068051151698452240,8277490072772134587,17417138712336326415,3311861161635411008,10447455801937802792,1953175703031352347,12822903844159332858,11652027128445242139,1961368153834918324,10773418566891729331,15110058453656477919,2520356746595898623,131374117933517851,13750005844906352645,221192541527851472,1130644864357104901,18157138552646083185,15366832462288187861,12704960775131824305,5833814877922861056,13511005794311571791,3152808960985143371,8591473015462888368,6285630607998034869,144203296931819579,12734556178767655093,6584064003057889459,12826339747221737531,13268442939904737200,1157571040960544992,15855770014059596732,5457442507622452238,15055683285188881904,15818067986822008917,22685321210695094,8964351946283094738,3310425206017595334]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_1 : LLN := [[w103,w0,w60,w1,w25,w3,w7,w62],[w103,w0,w60,w1,w25,w3,w7],[w73,w0,w60,w25,w3,w7,w62],[w73,w0,w25,w3,w7,w62],[w103,w0,w60,w25,w3,w7,w62],[w103,w0,w60,w25,w3,w7],[w109,w0,w1,w25,w3,w7,w62],[w103,w0,w1,w108,w25,w3,w7,w62],[w109,w0,w1,w108,w25,w7,w62],[w103,w0,w1,w108,w25,w7,w62],[w184,w0,w1,w183,w25,w3,w7,w62],[w184,w0,w1,w25,w3,w7,w62],[w103,w0,w1,w183,w25,w3,w7,w62],[w185,w0,w1,w25,w3,w7,w62],[w103,w0,w1,w25,w69,w3,w7,w62],[w103,w0,w26,w1,w2,w49,w7,w62],[w73,w0,w2,w3,w49,w7,w62],[w103,w0,w60,w2,w3,w49,w7,w62],[w103,w0,w60,w2,w3,w49,w7],[w104,w0,w1,w2,w49,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_1 : dx0 1 lr_T 7 lr_d_1_7_1 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 383 [3310453340669198593,13301799973327921064,8964351820931390347,15577371428699311631,3125979927490839040,16730302605879620342,10487612946718928374,17589806817552441198,4090034495570058180,17431499030022683664,8942340765351261250,1814373522343850776,17738378993227566123,10095817038917218241,2307252388707201067,2092997288442404144,17316394569324891068,8146924707787259890,15419193852549924130,12814365969553929457,49628736116424960,17595529658084621088,13526574490136475745,22724435756974980,12844055164421407442,34819540734692272,16077975808839119105,4557958923916609056,987506521461873492,7045350130771002641,8010587594039071115,5238445514446729662,1349026598221523851,3310569223896695555,17488369440032731977,3128046367439284525,1004782718881624758,12879187108325763879,15488923066970408195,16702937170197499]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_2 : LLN := [[w103,w0,w1,w36,w2,w49,w7,w62],[w115,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w74,w2,w3,w7,w62],[w116,w0,w1,w2,w3,w49,w7,w62],[w103,w0,w1,w2,w69,w49,w7,w62],[w191,w0,w1,w2,w3,w7,w62],[w103,w0,w5,w1,w2,w49,w7,w62],[w103,w0,w264,w1,w2,w49,w7,w62],[w73,w0,w1,w2,w49,w7,w62],[w103,w0,w60,w1,w2,w49,w7,w62],[w103,w0,w60,w1,w2,w49,w7],[w73,w0,w60,w2,w49,w7,w62],[w73,w0,w2,w49,w7,w62],[w103,w0,w60,w2,w49,w7,w62],[w103,w0,w60,w2,w49,w7],[w115,w0,w1,w2,w49,w7,w62],[w103,w0,w1,w74,w2,w49,w7,w62],[w115,w0,w1,w74,w2,w7,w62],[w103,w0,w1,w74,w2,w7,w62],[w103,w0,w1,w2,w49,w7,w38,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_2 : dx0 1 lr_T 7 lr_d_1_7_2 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 378 [15817644093555626033,22582885206462576,18151181833901667074,5778465042741378107,15817642787736340720,15799473550067257424,2307878237765570576,6876787457078468831,1183241710441806811,16070549954840344657,17739275605255719058,17722559086528214644,7025957637666821679,9508954911835812116,7444283529526739433,3310427876468520491,5722264325763219625,18032239968767089055,7045522274179957782,6410567411923316959,8016828617410655887,3759251432548654900,17431536401290171408,3568004925054268595,4840201015918367455,7112879216648155033,2814172194661398847,13551454609398955071,17561073370580452274,4275951915570559750,15817628563742412849,4273951252799360944,2879272781415255803,10583178785618352015,17271868591136854302,12647074997425142656,11893438960341774211,7276760380588875544,157500761595835]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_3 : LLN := [[w116,w0,w1,w67,w2,w49,w7,w62],[w116,w0,w1,w2,w49,w7,w62],[w103,w0,w1,w67,w2,w49,w7,w62],[w191,w0,w1,w2,w49,w7,w62],[w103,w0,w1,w2,w265,w49,w7,w62],[w103,w1,w2,w3,w7,w56,w76],[w77,w1,w2,w3,w7,w56,w62],[w73,w0,w1,w2,w3,w7,w56,w62],[w103,w0,w60,w1,w2,w3,w7,w56],[w73,w0,w60,w2,w3,w7,w56,w62],[w73,w0,w2,w3,w7,w56,w62],[w103,w0,w60,w2,w3,w7,w56,w62],[w103,w0,w60,w2,w3,w7,w56],[w104,w0,w1,w2,w3,w7,w56,w62],[w104,w0,w1,w36,w2,w7,w56,w62],[w103,w0,w1,w36,w2,w7,w56,w62],[w103,w0,w1,w2,w3,w56,w38,w62],[w103,w0,w1,w131,w2,w3,w7,w62],[w116,w0,w1,w2,w3,w7,w56,w62],[w185,w0,w1,w2,w3,w7,w56,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_3 : dx0 1 lr_T 7 lr_d_1_7_3 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 282 [13551348930067099696,18288556094623187027,3466588318580733058,117901800358233439,2051231721733621563,4828321642284648436,18208207984410800347,8342994162016045857,13455835068054441464,18208194927706255596,18208985017838882593,2306073972098677815,10804552698236587792,144250905274378411,645797014092214033,3355616453123337929,17044710822923149535,11727035394734881679,14632230443294165803,3311169230113158196,2368663166088594250,17037150352327728999,14031575882102666879,4283961982458135042,4317609792892838599,16280796331251367915,17940171629887160799,4969071489886056712,2158841120935179903,13284399477949038385,1161929560691843083,52143]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_4 : LLN := [[w103,w0,w1,w2,w3,w7,w125,w56],[w103,w0,w1,w2,w3,w7,w125],[w103,w1,w2,w3,w56,w62,w76],[w103,w1,w2,w3,w56,w76],[w77,w1,w2,w3,w56,w62,w76],[w77,w1,w2,w3,w56,w62],[w103,w0,w5,w1,w2,w3,w56,w62],[w103,w0,w26,w1,w2,w3,w56,w62],[w103,w0,w196,w1,w2,w3,w56,w62],[w73,w0,w1,w2,w3,w56,w62],[w103,w0,w60,w1,w2,w3,w56,w62],[w103,w0,w60,w1,w2,w3,w56],[w73,w0,w60,w2,w3,w56,w62],[w73,w0,w2,w3,w56,w62],[w103,w0,w60,w2,w3,w56,w62],[w103,w0,w60,w2,w3,w56],[w104,w0,w1,w2,w3,w56,w62],[w103,w0,w1,w36,w2,w3,w56,w62],[w104,w0,w1,w36,w2,w56,w62],[w103,w0,w1,w36,w2,w56,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_4 : dx0 1 lr_T 7 lr_d_1_7_4 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 499 [1589641740988100897,9383147429092520212,17900314053655290097,13311247123121037304,1243140898464575693,11475909624370037507,14356518983152419891,11736136469611522547,12262721480380571448,14625224431630223451,8894394010755002911,8341663490581279199,221028477717936188,17563829360368750595,8341662614870029401,13415645080834404879,11736166923699367411,716219398869681022,1287785396200260127,14087855518745832446,11237661807130151923,3607106353295553475,5841176119338799360,7831496972399654972,360484641138805096,2160621572024511760,3287380761840318193,17366164765958728691,16073705614377918395,16846267014575944114,3129754799423667075,4264329407134429686,17769252913081429488,4746623167456982045,10683610361937406830,16097750590636089241,2458394651639703474,13137526938525901279,4021516906793344498,663202922249609695,4893513939179082768,11066262051118445471,12889078430933653569,7343633892610683577,16074787388096725471,14336874249872864337,13910127071897759919,8338259687532149547,13813474501290346299,5778403874758577091,9344763746763912624,8145801026093505411,18103339359311758626,13059160315994127374,72334382999117054,61693530075869919,15563155245017198513,12463759215889872079,574178952367]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_5 : LLN := [[w103,w0,w1,w131,w2,w3,w56,w62],[w103,w0,w1,w2,w3,w56,w78,w62],[w116,w0,w1,w67,w2,w3,w56,w62],[w116,w0,w1,w2,w3,w56,w62],[w103,w0,w1,w67,w2,w3,w56,w62],[w103,w0,w1,w2,w197,w3,w56,w62],[w185,w0,w1,w2,w3,w56,w62],[w103,w0,w1,w2,w69,w3,w56,w62],[w103,w0,w1,w2,w3,w125,w56,w62],[w103,w0,w1,w2,w3,w125,w56],[w103,w0,w5,w1,w2,w3,w7,w76],[w77,w0,w5,w1,w2,w3,w7,w62],[w73,w0,w1,w2,w3,w7,w62,w76],[w103,w0,w60,w1,w2,w3,w7,w76],[w77,w0,w60,w1,w2,w3,w7,w62],[w73,w0,w1,w2,w3,w7,w76],[w77,w0,w60,w1,w2,w3,w7,w76],[w77,w0,w60,w1,w2,w3,w7],[w73,w0,w2,w3,w7,w62,w76],[w103,w0,w60,w2,w3,w7,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_5 : dx0 1 lr_T 7 lr_d_1_7_5 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 272 [13289261796966469648,12657349374937788683,7052598515111806710,62012245404085502,15978821024741048577,10326647649918111177,74153124632972531,1157631020525624819,1157433743572417627,7065568403772125919,14936823541172893552,17510288310386023256,18063956855939176221,1447361062752875689,17379815110965210609,9704051161488170592,2160527643525219759,10353735854035155174,1287937549436782267,14391580199327863708,12406579162207088906,13176810207303758569,1737816332287204706,9299151597760856365,3357552459209839718,18290854687356482127,14670918405156243485,3116970555393319391,221821249175896756,5348583906545836035,952284187]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_6 : LLN := [[w77,w0,w60,w2,w3,w7,w62],[w73,w0,w60,w2,w3,w7,w76],[w73,w0,w2,w3,w7,w76],[w77,w0,w60,w2,w3,w7,w76],[w77,w0,w60,w2,w3,w7],[w143,w0,w1,w2,w3,w7,w62,w76],[w103,w0,w144,w1,w2,w3,w7,w76],[w77,w0,w144,w1,w2,w3,w7,w62],[w143,w0,w1,w2,w3,w7,w62],[w103,w0,w144,w1,w2,w3,w7],[w143,w0,w2,w3,w7,w62,w76],[w103,w0,w144,w2,w3,w7,w76],[w77,w0,w144,w2,w3,w7,w62],[w143,w0,w144,w2,w3,w7,w62],[w143,w0,w2,w3,w7,w62],[w103,w0,w144,w2,w3,w7,w62],[w103,w0,w144,w2,w3,w7],[w103,w0,w1,w36,w2,w7,w76],[w77,w0,w1,w36,w2,w7,w62],[w103,w0,w1,w2,w3,w7,w38,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_6 : dx0 1 lr_T 7 lr_d_1_7_6 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 414 [657528857702973709,5373033233447172505,721634628614761283,7250643611255916064,5602420719622521311,13000967049670687124,11971095175547660536,14419950859124391583,4904775423028898723,13820308733863932559,15582751111809086627,3128926363986353981,16098154111408073027,2160153449170953345,1165213502899170200,17366221694648816831,362472558161860953,15952513892063183136,9505274073161260857,15432549316333254843,14670916778654768637,3794318830374614463,14670916226532983476,1445887763830581871,13820308727720325169,14041960483767787767,2158964267682896904,2159919751028192793,7833479842424133977,18208816981051304212,1167605768987642141,8880696044727375792,9554829999143692667,2962795222111793987,13227599478478824118,9946765727457213618,16284945589922148272,12139767230285871983,1213803368482463656,18085057662336438688,15603832858810763549,2160206225793883632,13659944993516965865,556766571435]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_7 : LLN := [[w77,w0,w1,w2,w3,w7,w38,w62],[w116,w0,w1,w2,w3,w7,w62,w76],[w103,w0,w1,w67,w2,w3,w7,w76],[w77,w0,w1,w67,w2,w3,w7,w62],[w80,w0,w1,w2,w3,w7,w62,w76],[w103,w0,w1,w79,w2,w3,w7,w76],[w77,w0,w1,w79,w2,w3,w7,w62],[w80,w0,w1,w79,w2,w3,w7,w62],[w80,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w79,w2,w3,w7,w62],[w132,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w266,w2,w3,w7,w62],[w267,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w2,w3,w7,w32,w62],[w201,w0,w1,w2,w3,w7,w62],[w73,w0,w5,w2,w3,w7,w62],[w103,w0,w5,w60,w2,w3,w7],[w104,w0,w5,w1,w2,w3,w7,w62],[w104,w0,w5,w1,w36,w2,w7,w62],[w103,w0,w5,w1,w36,w2,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_7 : dx0 1 lr_T 7 lr_d_1_7_7 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 207 [16120667797817863345,11501424147149401745,3593596095508364103,11470698713705993288,4305723838439486280,17829712289868029957,18267127040331203357,13279320004815026461,8336352223579671477,5101592306819465248,13284318183778320863,1297143796808573451,7502833293157600752,14173850431685493237,3251604913683566720,460671042687756753,11664150084719815942,7002266576820055394,3344235792849535252,16085201962234787515,13042442568820571168,8799457200113320195,7292313108752]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_8 : LLN := [[w103,w0,w1,w43,w2,w3,w7,w62],[w103,w0,w1,w2,w3,w7,w202,w62],[w268,w0,w1,w2,w3,w7,w62],[w73,w0,w26,w2,w3,w7,w62],[w103,w0,w26,w60,w2,w3,w7],[w104,w0,w26,w1,w2,w7,w62],[w138,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w113,w2,w3,w7,w62],[w103,w0,w1,w113,w2,w3,w7],[w73,w0,w1,w2,w129,w3,w7,w62],[w103,w0,w60,w1,w2,w129,w3,w7],[w73,w0,w1,w2,w3,w7,w121,w62],[w103,w0,w60,w1,w2,w3,w7,w121],[w103,w0,w1,w2,w3,w7,w121,w62],[w73,w0,w1,w36,w2,w3,w7,w62],[w104,w0,w60,w1,w2,w3,w7,w62],[w103,w0,w60,w1,w36,w2,w3,w7],[w73,w0,w60,w1,w36,w2,w7,w62],[w73,w0,w1,w36,w2,w7,w62],[w104,w0,w60,w1,w36,w2,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_8 : dx0 1 lr_T 7 lr_d_1_7_8 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 287 [13969000036561129488,7506530507343990786,15865614976197615872,7112957742129636704,4497152848716792309,11804512925821826587,13448171886833601292,7905747188287548918,12949447303355037211,16077379758001493267,15189017971188284960,1297125736715423760,940576998873435632,11664200796930525177,8906320984688099611,17712377018987056219,14553768778322975068,2159664980754467225,11664055284052062410,13169103635143923645,1004719869946109431,14055771251052437490,18205720151352393422,7782507140757959135,16106779651383993269,12817240861777297585,3709684865368322,18073985305136599762,17417005117313826795,2161660552602975360,5821779905869720955,12817028638829183504,1736]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_9 : LLN := [[w103,w0,w60,w1,w36,w2,w7,w62],[w103,w0,w60,w1,w36,w2,w7],[w73,w0,w1,w2,w3,w7,w38,w62],[w103,w0,w60,w1,w2,w3,w7,w38],[w73,w0,w1,w67,w2,w3,w7],[w116,w0,w60,w1,w2,w3,w7],[w73,w0,w1,w2,w3,w7,w62,w269],[w103,w0,w60,w1,w2,w3,w7,w269],[w185,w0,w60,w1,w2,w3,w7],[w73,w0,w1,w2,w3,w7,w62,w214],[w103,w0,w60,w1,w2,w3,w7,w214],[w73,w0,w113,w2,w3,w7,w62],[w138,w0,w60,w2,w3,w7,w62],[w103,w0,w60,w113,w2,w3,w7],[w201,w0,w60,w2,w3,w7,w62],[w73,w0,w206,w2,w3,w7,w62],[w103,w0,w206,w60,w2,w3,w7],[w73,w0,w60,w2,w129,w3,w7,w62],[w73,w0,w2,w129,w3,w7,w62],[w103,w0,w60,w2,w129,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_9 : dx0 1 lr_T 7 lr_d_1_7_9 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 324 [17780527756684017921,16139859595558923565,13288748080099087537,1088580412018164923,3313437524799389640,16103586664800973373,6714287657265789617,8894266674844717791,202676255911031263,3421904614730973196,13956867188242783734,12817013113535562992,8141152502549654812,8068753090800841836,17424291652896345016,2159395142756327300,17382801611498254636,13245894719260680717,4746597271821529539,13961922690853745594,6959758752810931910,2159880226318621073,8865606532662204852,17334651027980155289,1004321829518609709,18156557724786888129,4919832808901067231,16113085555309876241,11050977855085083346,13174187767658344220,6991770112872557409,15066264795501223776,4948363014591964777,2158960618421749254,17402212512539205516,2158960549702716717,17351276431381946268,1980436074557717805,1986564121673149942,16263485477969852207,13817571017515720513,1779405327376169153,7377403952]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_10 : LLN := [[w103,w0,w60,w2,w129,w3,w7],[w268,w0,w60,w2,w3,w7,w62],[w73,w0,w239,w2,w3,w7,w62],[w103,w0,w239,w60,w2,w3,w7],[w73,w0,w2,w3,w146,w7,w62],[w103,w0,w60,w2,w3,w146,w7,w62],[w103,w0,w60,w2,w3,w146,w7],[w73,w0,w60,w2,w3,w7,w121,w62],[w73,w0,w2,w3,w7,w121,w62],[w103,w0,w60,w2,w3,w7,w121,w62],[w103,w0,w60,w2,w3,w7,w121],[w73,w0,w60,w36,w2,w3,w7,w62],[w73,w0,w36,w2,w3,w7,w62],[w104,w0,w60,w2,w3,w7,w62],[w103,w0,w60,w36,w2,w3,w7],[w73,w0,w60,w36,w2,w7,w62],[w73,w0,w36,w2,w7,w62],[w104,w0,w60,w36,w2,w7,w62],[w103,w0,w60,w36,w2,w7,w62],[w103,w0,w60,w36,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_10 : dx0 1 lr_T 7 lr_d_1_7_10 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 475 [17090581912497100977,17320593004692692859,11664810926546088989,6989694067830477279,2044667413489966944,13267435509784125446,7572996701533717666,5556863270208216566,10036989879383088998,3327586955360801812,2157702398424774249,13158706636461663837,3110599495533341613,13605901883887641273,2170159061721226737,216502066437893004,3115978508972767156,3110715543338005291,2160551205642875577,6944834486440500205,10758998299673931916,2161379146562531471,10028286870835632974,17402251681640560564,2268561073393065517,17441872426553021436,2158015037161091295,17730848353725193054,4751825016477896221,1781141627850387935,2158683603307732473,3395151039692327461,6853898980233360523,10063500014873276895,144291364074031626,18261880905489314667,2160535650886628637,7768460814871289711,16099015724093087226,17990441110696774114,4980407514676706845,18054012942683086326,16072486925337825053,3310322807381927921,6637730536112652478,18076309600855196383,16105138056190730285,3311292375030952673,18072432884153769841,16105138069629296173,17366688631019786210,10012848938271137837,207076108569825759,17417688776206003709,1946168549649121581,144293492043065359,17438746151882717803,16114921505914216352,7002528333656096258,18163037285846802235,5834416474596968977,3312981225385542863,1293341563338824673,17500893796596586748,8943573561753182643,1967105664295821132,12200778538155297103,17874536009547121375,17515308123453799965,47561251712]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_11 : LLN := [[w73,w0,w2,w3,w46,w7,w62],[w103,w0,w60,w2,w3,w46,w7,w62],[w103,w0,w60,w2,w3,w46,w7],[w73,w0,w60,w2,w3,w7,w38,w62],[w73,w0,w2,w3,w7,w38,w62],[w103,w0,w60,w2,w3,w7,w38,w62],[w103,w0,w60,w2,w3,w7,w38],[w73,w0,w67,w2,w3,w7,w62],[w116,w0,w60,w2,w3,w7,w62],[w103,w0,w60,w67,w2,w3,w7],[w73,w0,w60,w67,w2,w3,w7],[w73,w0,w67,w2,w3,w7],[w116,w0,w60,w67,w2,w3,w7],[w116,w0,w60,w2,w3,w7],[w73,w0,w60,w2,w3,w7,w62,w269],[w73,w0,w2,w3,w7,w62,w269],[w103,w0,w60,w2,w3,w7,w269],[w73,w0,w2,w3,w7,w30,w62],[w103,w0,w60,w2,w3,w7,w30,w62],[w103,w0,w60,w2,w3,w7,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_11 : dx0 1 lr_T 7 lr_d_1_7_11 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 420 [12806314410783415324,1985114484061090482,1963623430677722139,13110786773136552321,12805452462434726321,16079806559626726641,1359835774999136242,17500864104523509239,17401657278140984825,17722191319628102072,17415896057478086957,10023766121669878317,3220385729355193324,1275904773808381699,14928865360346860312,12807941430336942815,13180940014709621745,3241205107942879665,3310632200653844703,3120511943244979106,4907728622231674764,13907399541813949151,8006918345668430395,3665731917037252088,17582529587893690177,73147210126065453,17925087686979111200,78726192506597933,278945017083477492,1964830885348122628,16275815341153436127,16076596420329791302,5117178910294799619,3394381729438646735,5174575448360574785,2159531955860987787,14923553614590041999,18387621203459386865,15294787835298579423,16088884128378723913,17384370942816155954,279202483663769661,15110109037820132858,10338000325876703049,16087106218076609347,17416302528082868193,4463545715612654364,13619974995428171712,2169489493229321713,13313129999673043124,3310624227109997329,16076620186164337645,10043275391180848690,18154536949414683313,11758320005628781101,3110733019023028447,4805407534033939956,16081171127148314923,10512159179142803475,16131645318538996523,17451693863187904290,13069]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_12 : LLN := [[w73,w0,w2,w69,w3,w7,w62],[w185,w0,w60,w2,w3,w7,w62],[w103,w0,w60,w2,w69,w3,w7],[w73,w0,w60,w2,w69,w3,w7],[w185,w0,w60,w2,w69,w3,w7],[w185,w0,w60,w2,w3,w7],[w73,w0,w2,w3,w7,w62,w213],[w103,w0,w60,w2,w3,w7,w213],[w73,w0,w60,w2,w3,w7,w62,w214],[w73,w0,w2,w3,w7,w62,w214],[w103,w0,w60,w2,w3,w7,w214],[w84,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w2,w82,w3,w7,w62],[w104,w0,w1,w2,w3,w71,w62],[w103,w0,w1,w2,w3,w7,w71,w62],[w103,w0,w1,w2,w3,w71,w62],[w209,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w2,w3,w7,w186],[w187,w0,w1,w2,w3,w7,w62],[w104,w0,w1,w3,w7,w38,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_12 : dx0 1 lr_T 7 lr_d_1_7_12 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 465 [4939116497764828795,1005220669736831515,149708472723391555,12982546028194562875,11637594197979341987,4755855348705002160,16108427762866734153,78725312760841282,4488032743107458740,16081026848300698507,1157688016170074593,2319703412864062431,3311414512142074548,17384652411679042404,16085568451399086397,1093040678768604386,18135761834881008637,16087898780549903500,8133266731825543393,13915044414158417404,11725436277304980145,16080977080257360607,12876668406359409712,3139258206805502770,1349042156970631076,4115781097535510705,12155701665623911930,14124187287645380395,11653981989040763656,4252436175136476203,8632339992796069968,13563711428001773004,5778403874758738655,1942653108867948448,22608506067466296,13700195581196713552,16069723269170043737,74358342481391857,17339053445048475930,11723397218122563377,13464508049041650143,1432069983701402317,14217192244016141244,16393633962573029190,10140573026898846593,3472427860146834363,13419088831990202897,3184644032066424316,14104342453444456507,8006824765169908169,13529007150601050939,78885571]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_13 : LLN := [[w103,w0,w1,w36,w3,w7,w38,w62],[w104,w0,w1,w67,w2,w3,w7,w62],[w116,w0,w1,w36,w2,w3,w7,w62],[w104,w0,w1,w2,w7,w30,w62],[w103,w0,w1,w36,w2,w7,w30,w62],[w104,w0,w1,w2,w69,w7,w62],[w185,w0,w1,w36,w2,w7,w62],[w104,w0,w1,w2,w82,w7,w62],[w84,w0,w1,w36,w2,w7,w62],[w103,w0,w1,w36,w2,w82,w7,w62],[w84,w0,w1,w2,w82,w7,w62],[w103,w0,w1,w2,w82,w7,w62],[w267,w0,w1,w36,w2,w7,w62],[w104,w0,w270,w1,w2,w7,w62],[w104,w0,w1,w2,w7,w71,w62],[w103,w0,w1,w36,w2,w7,w71,w62],[w104,w0,w1,w36,w2,w71,w62],[w104,w0,w1,w2,w71,w62],[w103,w0,w1,w36,w2,w71,w62],[w209,w0,w1,w36,w2,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_13 : dx0 1 lr_T 7 lr_d_1_7_13 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 461 [16126122657321241777,17428649290378215762,3313226416048520025,12683458973240844260,2158265215206542083,14102090203183926223,13686965980005380811,12948618965526326780,12016647608426779955,16950190809500611039,16127739863154495504,6146575804682735123,5777057658270775916,5781252415639773179,3311189853868458496,13281923570931071776,1223796279043156819,14102180008548266043,16085552541428666300,4984907899828679426,18015811453145969589,13137808826707165229,1220825142467767024,12691389285157634599,8083384867751854015,6033225769553705979,1131447927323841247,82154482367852560,10511313260366209029,10389232606633467387,3313445039161458616,2345074541974124789,1297134684810319109,2259215054684687856,4275371530549678792,4274587710193382741,267120075721589450,14894739546829048620,7124428854569857970,12884434267877389493,3314371007738817555,588991545787735862,12228369201489924357,13086090791759755701,17697743235301129721,11192605382361301565,11181394962715138511,17634330467613848031,698837192702645805,11574341468409633281,16116178477619949040,16116615614618905009,397103710010734434,4466748255349968912,18044891596253562337,189974008109]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_14 : LLN := [[w104,w0,w1,w149,w2,w7,w62],[w103,w0,w1,w36,w2,w7,w186],[w187,w0,w1,w36,w2,w7,w62],[w104,w0,w1,w36,w7,w38,w62],[w103,w0,w1,w36,w7,w38,w62],[w104,w0,w1,w36,w67,w2,w7,w62],[w116,w0,w1,w36,w67,w2,w7,w62],[w116,w0,w1,w36,w2,w7,w62],[w103,w0,w1,w36,w67,w2,w7,w62],[w211,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w2,w3,w38,w30,w62],[w103,w0,w1,w2,w123,w7,w62],[w185,w0,w1,w2,w3,w7,w38,w62],[w194,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w2,w3,w7,w195],[w116,w0,w1,w2,w75,w3,w7,w62],[w81,w0,w1,w67,w2,w3,w7,w62],[w81,w0,w1,w2,w75,w3,w7,w62],[w81,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w2,w75,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_14 : dx0 1 lr_T 7 lr_d_1_7_14 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 350 [3311645139283563445,13119794571824682422,9990570347107183443,18061876504696270325,3312881410602886701,13526604559184748342,146949318383628420,7052587501174609184,17898113361635818151,446101791197241869,4463263777022480428,13294491057429594226,11185693726069732032,73381074341912395,10537842597737014239,9276728815775648546,1360011349823689183,3312509873562922490,17294474032830106407,737348088111632941,4759724611900416735,14919234991688589323,3615824333355294204,16121491691444789983,75362807052244000,14371180118796599473,16077212612410138433,16100982129608751651,73872748916224338,8277346872281051418,2512920295592487159,16106206768236333962,14637506986436922403,360486023463964754,9516632910504855584,9831282171018343436,9219977503044318208,845410884593573769,14917311961329678523,4859910723262782799,1215343284184178481,14703408495957621776,2157681463947812060,17668429761646366039,16093032739451459373,100655607088753]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_15 : LLN := [[w116,w0,w1,w2,w3,w215,w7,w62],[w116,w0,w1,w2,w3,w7,w212,w62],[w103,w0,w1,w2,w3,w7,w212,w62],[w116,w0,w1,w2,w3,w7,w30,w62],[w116,w0,w1,w2,w3,w7,w62,w213],[w116,w0,w1,w2,w3,w7,w62,w214],[w103,w0,w271,w2,w3,w7,w62],[w272,w0,w1,w2,w3,w7,w62],[w272,w0,w1,w2,w204,w7,w62],[w103,w0,w1,w2,w204,w7,w62],[w103,w0,w1,w216,w2,w3,w7,w62],[w217,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w2,w3,w7,w150],[w124,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w2,w3,w190,w7,w62],[w185,w0,w1,w2,w3,w219,w7,w62],[w103,w0,w1,w2,w3,w7,w218,w62],[w103,w0,w273,w2,w3,w7,w62],[w203,w0,w1,w220,w2,w3,w7,w62],[w203,w0,w1,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_15 : dx0 1 lr_T 7 lr_d_1_7_15 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 305 [10605396772370177872,13023212903963045041,16071995628606991488,3687867604538359331,2306688194750451724,845405124946506507,12691430772741181115,11796428511046017027,361331729837538059,4275415439640756257,1169621658973221050,9453251331726446896,12734177732883914227,16081231772309306240,17366176738024927298,585475991970837053,3180717763304325623,14645715128133989071,3310929023050647584,14738801327883401319,144242387881685249,2161076322091957440,6143718328090168711,9903942607166443835,16123236243500545460,4912846663318853186,8084268851065728219,15815370202435514880,17306693795208445370,2307816340803560749,17889106591609222960,12046556967741433133]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_16 : LLN := [[w103,w0,w1,w220,w2,w3,w7,w62],[w103,w0,w274,w2,w3,w7,w62],[w103,w0,w1,w221,w2,w3,w7,w62],[w103,w0,w228,w2,w25,w3,w7,w62],[w68,w0,w1,w25,w3,w7,w62],[w227,w0,w1,w2,w3,w7,w62],[w70,w0,w1,w2,w25,w3,w7,w62],[w103,w0,w228,w25,w3,w7,w62],[w227,w0,w1,w25,w3,w7,w62],[w70,w0,w1,w25,w3,w7,w62],[w103,w0,w1,w25,w3,w7,w171,w62],[w103,w0,w228,w2,w3,w49,w7,w62],[w68,w0,w1,w2,w3,w49,w7,w62],[w70,w0,w1,w2,w49,w7,w62],[w230,w0,w1,w2,w3,w7,w62],[w103,w0,w228,w2,w49,w7,w62],[w68,w0,w1,w2,w49,w7,w62],[w103,w0,w1,w2,w231,w49,w7,w62],[w230,w0,w1,w2,w49,w7,w62],[w103,w0,w1,w2,w49,w7,w171,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_16 : dx0 1 lr_T 7 lr_d_1_7_16 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 339 [13490545414842101809,3683947806902124808,15819941149834699651,13526759590250682508,9983220895651541307,13484393024032084107,808446658423419696,3458958788395074315,3311046273581327104,13525166249007248359,3550337901827130132,10936926292511166769,1190317581784395257,3688653850325225776,3508498254578483935,15789623665916660667,5878005910363658096,1386410091853568823,17438785608299022611,15789623665916660013,249203408276051824,986851300294595329,12931357551137411559,5207323434955351293,5600379581100955972,842774564002005256,3313684913279131443,18137176279372455929,12826305696442618685,8491869094559577869,1118145111237393843,0]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_17 : LLN := [[w103,w0,w228,w2,w3,w7,w56,w62],[w68,w0,w1,w2,w3,w7,w56,w62],[w70,w0,w1,w2,w3,w7,w56,w62],[w103,w0,w1,w2,w3,w171,w56,w62],[w103,w0,w228,w2,w3,w56,w62],[w68,w0,w1,w2,w3,w56,w62],[w103,w0,w1,w2,w231,w3,w56,w62],[w70,w0,w1,w2,w3,w56,w62],[w103,w0,w1,w2,w3,w56,w232,w62],[w103,w243,w1,w2,w3,w7,w76],[w103,w0,w228,w2,w3,w7,w76],[w103,w0,w1,w2,w231,w3,w7,w76],[w77,w0,w233,w2,w3,w7,w62],[w89,w0,w1,w2,w3,w7,w62],[w77,w0,w1,w2,w234,w3,w7,w62],[w160,w0,w1,w2,w3,w7,w62],[w68,w0,w5,w1,w2,w3,w7,w62],[w70,w0,w5,w1,w2,w3,w7,w62],[w70,w0,w26,w1,w2,w7,w62],[w65,w0,w60,w1,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_17 : dx0 1 lr_T 7 lr_d_1_7_17 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 278 [1190222010055266959,818016806753996832,5345193323668087519,1005009762869501815,10323528758866959235,16088127684958425874,9851847583194171554,3459627836875441371,16082832415939148561,13492418208173258930,5306048893753017055,1238507521962139579,12889112048765177859,14042183193939074866,11736293827398405617,14677528020493858890,16126016186468304312,9573395759606548642,3544629271216104159,13415656705980178193,221010717725442264,11736322574672142896,4375911340366900732,1238508427318320945,11736322867805757443,1225952631062752350,5844635548738517938,15803907231918134545,14294741880585189916,0]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_18 : LLN := [[w65,w73,w0,w1,w2,w3,w7,w62],[w65,w0,w1,w2,w3,w7,w62],[w229,w0,w1,w2,w3,w7,w62],[w73,w0,w60,w2,w3,w7,w62],[w68,w0,w60,w1,w2,w3,w7,w62],[w70,w0,w60,w1,w2,w3,w7,w62],[w68,w103,w0,w60,w1,w2,w3,w7],[w68,w0,w60,w1,w2,w3,w7],[w70,w103,w0,w60,w1,w2,w3,w7],[w70,w0,w60,w1,w2,w3,w7],[w65,w73,w0,w60,w2,w3,w7,w62],[w65,w0,w60,w2,w3,w7,w62],[w229,w0,w60,w2,w3,w7,w62],[w73,w0,w241,w2,w3,w7,w62],[w65,w73,w0,w2,w3,w7,w62],[w73,w0,w2,w275,w3,w7,w62],[w229,w73,w0,w2,w3,w7,w62],[w73,w0,w2,w3,w240,w7,w62],[w73,w0,w2,w3,w7,w170,w62],[w68,w0,w60,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_18 : dx0 1 lr_T 7 lr_d_1_7_18 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 365 [1156411548646635446,81701676545016240,6967877353770545887,16076739260955418395,1297124838313346002,17367318675508843856,16794339862839868717,4743099563935931235,7798634769686859796,12785986880952317627,3905710957102428955,3312840490993186575,13190939661391870747,15806840788083503356,3592494272358594486,9430283575464366479,10312358160801591755,10312165540155011521,17760916265350842049,3737706903389619824,16138418298813477416,1973635325744773778,279063945041142495,3103051877584199490,14808643720516337824,4629131056380587505,10596399625599740700,14275400590365200779,11003646486414396264,18101057120453145567,13310310346475422525,16075649409039932257,3311485890587392914,17604639082827160814,10850887503746654269,7940935880975430118,11006573048369170630,13310310297433651740,14952759628594732898,12810211924250406385,10836095710860315464,12997463151764960870,3521648558269317816,18438545456111167675,10043524566042517293,3459627840939745094,18387630730192624418,1067875351674356]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_19 : LLN := [[w70,w0,w60,w2,w3,w7,w62],[w103,w0,w243,w60,w2,w3,w7],[w68,w103,w0,w60,w2,w3,w7],[w68,w0,w60,w2,w3,w7],[w103,w0,w60,w2,w231,w3,w7],[w70,w103,w0,w60,w2,w3,w7],[w70,w0,w60,w2,w3,w7],[w103,w0,w60,w2,w3,w259,w7],[w103,w0,w60,w2,w3,w7,w171],[w0,w162,w1,w2,w3,w7,w62],[w261,w104,w0,w1,w2,w3,w62],[w0,w1,w2,w3,w7,w62,w168],[w104,w0,w1,w36,w2,w7,w62],[w169,w0,w1,w2,w3,w7,w62],[w70,w0,w1,w36,w2,w7,w62],[w0,w162,w1,w36,w2,w7,w62],[w66,w104,w0,w1,w36,w2,w7,w62],[w66,w104,w0,w1,w36,w7,w62],[w261,w104,w0,w1,w36,w2,w62],[w0,w1,w36,w2,w7,w62,w168]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_19 : dx0 1 lr_T 7 lr_d_1_7_19 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 506 [12912667520131994384,17612394179141280818,16123746429791056189,12819850455894035216,10516713583460686647,4090028822064134323,12895793114190700491,1386187514547774235,4223864022634939359,1961830968826519499,14496511687222592223,14784746598860205555,11953362425009273371,13775932627933721311,16076640045165985274,13237798134036412227,10500355528371184049,13313119729150197171,13003086138430730940,14673909821684858354,16082654415678280491,3310908528486382050,3105563950534568877,16089723139186155307,16347903907519908274,16347903293339583154,16081065432029971130,13421816691513888787,13959654395351896754,18244328156857639608,3312316456615850765,13198820964952104783,12879187361769113459,4322228265983935747,4464557323846364348,5457254785511803860,4276796033395392571,16084259930008434108,273368051204950242,23123901974446851,13419424727415633154,1156083001090591571,7805638667714695472,5769177903860166131,986851323997607185,16081328299894555109,1431968431930170131,4256107453886742463,4297477825180803696,13020684655412507333,10516593614158248825,14374299389331895477,14209487917280961467,4818663306763916475,1027910654545429693,384278601938588597,14199937651225291861,167244859705540082,517]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_20 : LLN := [[w103,w0,w243,w1,w36,w2,w7,w62],[w103,w0,w228,w36,w2,w7,w62],[w169,w0,w1,w36,w2,w7,w62],[w68,w0,w1,w36,w2,w7,w62],[w103,w0,w1,w36,w2,w7,w171,w62],[w103,w0,w228,w2,w3,w46,w7,w62],[w244,w0,w1,w2,w3,w7,w62],[w103,w0,w228,w2,w3,w7,w38,w62],[w68,w0,w1,w3,w7,w38,w62],[w70,w0,w1,w2,w3,w7,w38,w62],[w103,w0,w1,w2,w3,w171,w38,w62],[w238,w0,w1,w2,w3,w7,w62],[w68,w0,w1,w67,w2,w3,w7,w62],[w68,w0,w1,w67,w3,w7,w62],[w245,w0,w1,w67,w2,w3,w7,w62],[w68,w116,w0,w1,w2,w3,w7,w62],[w68,w0,w1,w2,w3,w7,w62],[w245,w116,w0,w1,w2,w3,w7,w62],[w245,w0,w1,w2,w3,w7,w62],[w70,w0,w1,w67,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_20 : dx0 1 lr_T 7 lr_d_1_7_20 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 267 [1928089157399941343,7506920190754495002,6043742531945804511,6980451364281231520,16502634136852238479,2584833445907637953,3026508121720931669,15793544111859895218,11581749655266054879,4464460173226668731,3463421502587975826,8577962774396668689,14689540267114885916,1007270858171986226,17346681645313393911,3311465920192252461,838300632965172061,14768111332829023051,16081777898246258162,1369385293231760351,3678042463605555377,13478129290472926712,12906114762310427011,4464206544631443456,16106268098527546112,2368770524762059091,12836103573708278708,13750298039886744331,74876600331219120,18044891651196977201,5837754738778943549]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_21 : LLN := [[w103,w0,w228,w2,w3,w7,w30,w62],[w68,w0,w1,w2,w3,w7,w30,w62],[w70,w0,w1,w2,w7,w30,w62],[w247,w0,w1,w2,w3,w7,w62],[w63,w0,w1,w2,w69,w3,w7,w62],[w70,w0,w1,w2,w69,w7,w62],[w63,w185,w0,w1,w2,w3,w7,w62],[w63,w0,w1,w2,w3,w7,w62],[w70,w0,w1,w2,w3,w7,w62],[w68,w0,w228,w2,w3,w7,w62],[w70,w0,w228,w2,w3,w7,w62],[w103,w0,w60,w2,w3,w7,w62],[w103,w0,w60,w2,w3,w7],[w103,w0,w1,w2,w3,w72,w62],[w68,w0,w276,w2,w3,w7,w62],[w68,w0,w1,w2,w3,w72,w62],[w70,w0,w1,w2,w231,w3,w7,w62],[w103,w0,w1,w251,w2,w7,w62],[w70,w0,w1,w2,w259,w7,w62],[w70,w0,w277,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_21 : dx0 1 lr_T 7 lr_d_1_7_21 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 352 [228752865259885515,917803734459679711,1432086528392655067,1238508362341170672,17518025595871561475,6202546511448510781,7805638713044054805,16085542564042718708,9010751462201107,16099518942742545119,4465340879594190802,12739596890387903953,8578708579103736067,5598947740390464599,1126800512933630257,3551287093086052151,17517025848431014417,1707146898973543981,12978048315076653105,15194918126641297602,16809899691316556222,377733836944317288,2896059938526432283,17546924799171961394,10067981978037343037,1779523359511956443,14676900091790336819,12840364118721296563,7223196984938804011,73592778318888122,12849859490361659668,9529040721783504368,12912247548443066552,8837256487469807373,5995154285637342008,1221543489391505807]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
def lr_d_1_7_22 : LLN := [[w70,w0,w1,w2,w260,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_7_22 : dx0 1 lr_T 7 lr_d_1_7_22 := vc0 (nl_not := 0) (nl_bin := 709) (next_not := []) (next_bin := lr_d_1_6) (nx_not := []) (nx_bin := lr_x_1_6) (gx0 lr_P 5 [1421652493536497]) lr_cfg (fun _ => qh0 0 lr_T 7) (fun _ => lr_l_1_6) rfl lr_n_1_6 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def lr_d_1_7 : LLN := ((((lr_d_1_7_0 ++ lr_d_1_7_1) ++ (lr_d_1_7_2 ++ (lr_d_1_7_3 ++ lr_d_1_7_4))) ++ ((lr_d_1_7_5 ++ (lr_d_1_7_6 ++ lr_d_1_7_7)) ++ (lr_d_1_7_8 ++ (lr_d_1_7_9 ++ lr_d_1_7_10)))) ++ (((lr_d_1_7_11 ++ (lr_d_1_7_12 ++ lr_d_1_7_13)) ++ (lr_d_1_7_14 ++ (lr_d_1_7_15 ++ lr_d_1_7_16))) ++ ((lr_d_1_7_17 ++ (lr_d_1_7_18 ++ lr_d_1_7_19)) ++ (lr_d_1_7_20 ++ (lr_d_1_7_21 ++ lr_d_1_7_22)))))
set_option maxRecDepth 16384 in
theorem lr_l_1_7 : dx0 1 lr_T 7 lr_d_1_7 := (kh0 (kh0 (kh0 (kh0 lr_l_1_7_0 lr_l_1_7_1) (kh0 lr_l_1_7_2 (kh0 lr_l_1_7_3 lr_l_1_7_4))) (kh0 (kh0 lr_l_1_7_5 (kh0 lr_l_1_7_6 lr_l_1_7_7)) (kh0 lr_l_1_7_8 (kh0 lr_l_1_7_9 lr_l_1_7_10)))) (kh0 (kh0 (kh0 lr_l_1_7_11 (kh0 lr_l_1_7_12 lr_l_1_7_13)) (kh0 lr_l_1_7_14 (kh0 lr_l_1_7_15 lr_l_1_7_16))) (kh0 (kh0 lr_l_1_7_17 (kh0 lr_l_1_7_18 lr_l_1_7_19)) (kh0 lr_l_1_7_20 (kh0 lr_l_1_7_21 lr_l_1_7_22)))))
def lr_x_1_7 := p9 lr_d_1_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_1_7 : 441 = lr_d_1_7.length := by decide +kernel
def lr_d_1_8_0 : LLN := [[w103,w0,w1,w2,w25,w3,w7,w62],[w103,w0,w1,w25,w3,w7,w62],[w103,w0,w1,w2,w3,w49,w7,w62],[w103,w0,w1,w2,w49,w7,w62],[w103,w0,w1,w2,w3,w7,w56,w62],[w103,w0,w1,w2,w3,w56,w62],[w103,w0,w1,w2,w3,w7,w62,w76],[w103,w0,w1,w2,w3,w7,w76],[w77,w0,w1,w2,w3,w7,w62,w76],[w77,w0,w1,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8_0 : dx0 1 lr_T 8 lr_d_1_8_0 := vc0 (nl_not := 0) (nl_bin := 441) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (gx0 lr_P 553 [2157421107594784784,809836427629038381,2368712122098114304,8866598850392339893,13407006018344177021,13478072490001478608,9279679861460367883,12707895761866263483,16082659735458546453,4397621128735012561,6583003601433337328,2268755918310591263,16210843979798757875,12734141185943187487,3734572296436675547,12474391636083671304,2159247356143204144,9633434579297634253,17383644401489620827,18138259748336826548,8844427396653221632,412080455615742152,3539215639852888411,16275781442028360159,9720371213170126960,1116135646438579035,16572806080862582000,18410434866714599299,13226297431189829763,17298332457368486141,16275731846985231901,14115400874765060,6595276322234896652,8033028593778307019,1655839426829329394,15818796572189177487,9331190383167147691,17433488424468962179,2159442895064981983,2157277521549144206,18176347069787517358,17838602542883364678,9450229322741084145,11741252934170967871,18282225589645458232,3536452788646281028,18208305837631471664,881174222662949827,4175893614003197940,12707815317443344907,4387033652379131381,6559593785628418527,13235471752843636622,3575850375334919644,17374307506569719720,4232466345821387576,6566251568415379768,16078123760024967936,10324360755227721472,962429704786934334,2158088360843661361,513161812073635838,9437545565474966275,12525776492669808767,12649197793580014775,3647857409960639033,63666810]) lr_cfg (fun _ => qh0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_d_1_8_1 : LLN := [[w103,w0,w5,w1,w2,w3,w7,w62],[w103,w0,w26,w1,w2,w3,w7,w62],[w73,w0,w60,w1,w2,w3,w7,w62],[w73,w0,w1,w2,w3,w7,w62],[w103,w0,w60,w1,w2,w3,w7,w62],[w103,w0,w60,w1,w2,w3,w7],[w73,w0,w60,w2,w3,w7,w62],[w73,w0,w2,w3,w7,w62],[w103,w0,w60,w2,w3,w7,w62],[w103,w0,w60,w2,w3,w7],[w104,w0,w1,w36,w2,w3,w7,w62],[w104,w0,w1,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8_1 : dx0 1 lr_T 8 lr_d_1_8_1 := vc0 (nl_not := 0) (nl_bin := 441) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (gx0 lr_P 623 [16073763789568213776,11482806876226126577,13233668631494261460,1007596559548300282,17900102934640779202,13801395757758630,17428748082236555546,18388127973876899844,13306086286889232423,8864225356259777341,14824402516588410874,126205371751993474,13776062356202289952,13149217571305036905,10502617117353971191,8006820518977581408,472629410049552863,13238747900490703084,5733292455257660823,5474047898439727871,13745240810966683259,16103514901567107303,14681712915323419697,15042531589888142320,1259618886563578306,2157416764644241411,17850389986200912063,796177232056106801,8910284774537407354,935043163584625644,9777610131257682972,16073764316881221553,18370709601396849905,8788362411454037789,2059305553891932539,3593739341248042287,9844775798077680568,1043629983973941115,2032282302158699500,3310533380450066412,2318775191729266432,7606887323344628742,8006432772276961759,7422459167806795677,7228804296134971871,14339116676068525263,15924378374333200335,4741947849070550516,16111207512845418975,3311556258878583554,8899163435967897440,7201325744210678155,14967977861058594297,12674851181475900664,2161386362099932663,17025891345458388919,16082661822037007807,4625278193504372994,16641152042455110802,14936908660331226105,6556061983958290243,16083323898193633260,584892662666938993,207058514672405491,15000923023104047899,17299135341340263135,4746673142035648813,18007075004438539679,17749212956953042835,440788492052567325,17072300416752613839,3134093555233247,18182544303036833797,13428469509456768965,5799038477007982064,804955851537453791,730990794461458491,13257765521481346549,11504223101931237235,11528171864991944885,4254601123009927929,4115711243301112764,10511214140313548043,172702583]) lr_cfg (fun _ => qh0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_d_1_8_2 : LLN := [[w103,w0,w1,w36,w2,w3,w7,w62],[w104,w0,w1,w36,w2,w7,w62],[w103,w0,w1,w36,w2,w7,w62],[w103,w0,w1,w2,w3,w46,w7,w62],[w103,w0,w1,w2,w3,w7,w38,w62],[w116,w0,w1,w67,w2,w3,w7,w62],[w116,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w67,w2,w3,w7,w62],[w103,w0,w1,w2,w3,w7,w62,w269],[w103,w0,w1,w2,w3,w7,w30,w62],[w185,w0,w1,w2,w69,w3,w7,w62],[w185,w0,w1,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8_2 : dx0 1 lr_T 8 lr_d_1_8_2 := vc0 (nl_not := 0) (nl_bin := 441) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (gx0 lr_P 627 [47027071491350544,6566248978577316362,12174344834932342399,12360638992083625914,4218339589930622458,9408546343225360863,13464507821531810747,488942784892077245,5414084513079942933,1359894270547071711,13371714319432011709,18087846367179370687,818515762444623706,13113486086143736907,2157402201366852291,17344685678136259898,18132812319621618205,17378827739907304944,1309977987527866897,18229201449878073355,863522476369502203,18054847753732733455,11528171659580132058,13329611442483371517,16116312281685040628,11664228605482022817,17298478224727804814,16071992952981893677,818371667104412706,9705075716490577799,9275934983640370955,17298472110388918284,442160955180274221,12908022615809401567,18410445896535911920,8866649825690213142,16072096719040281759,1373020435144110737,17346189138175507384,828920431993625373,13907405969860714252,13992115744509406704,11338689462520558080,7430363301401656911,16121512228044267276,869406781472488609,16297959484995604672,337783179848917727,13675268074869142028,6265834463930730960,5695939778826848095,16140053886701728952,13664448249546721137,17634912725639410864,2158559792577960733,3310990198581498107,2306180417736335266,11743205645387685723,2158363844051803640,11664264889533704247,3463414063830875070,17344241787191626513,17344967156484006445,16071953695303922681,13527471535802527937,13525629866998696867,3310447210793074874,8295635130160820275,8680045578563171039,15500823058483804940,5484804567955217912,9453300959502120971,7790647670237673435,17676737586397251704,6146665067659162413,11249416996891421804,486758711593479253,13043993721395404565,2368737617692012019,5582020363769267974,14363880037476709367,2159123782968592066,12817011960874752568,733026653109067970]) lr_cfg (fun _ => qh0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_d_1_8_3 : LLN := [[w103,w0,w1,w2,w69,w3,w7,w62],[w103,w0,w1,w2,w3,w7,w62,w213],[w103,w0,w1,w2,w3,w7,w62,w214],[w103,w0,w243,w1,w2,w3,w7,w62],[w278,w103,w0,w1,w2,w3,w7,w62],[w103,w0,w228,w2,w3,w7,w62],[w68,w103,w0,w1,w2,w3,w7,w62],[w68,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w2,w231,w3,w7,w62],[w70,w103,w0,w1,w2,w3,w7,w62],[w70,w0,w1,w2,w3,w7,w62],[w103,w0,w1,w2,w3,w259,w7,w62],[w103,w0,w1,w2,w3,w7,w171,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_8_3 : dx0 1 lr_T 8 lr_d_1_8_3 := vc0 (nl_not := 0) (nl_bin := 441) (next_not := []) (next_bin := lr_d_1_7) (nx_not := []) (nx_bin := lr_x_1_7) (gx0 lr_P 608 [3311605907792674832,17924853577368600691,2158363846698553139,13970073391089821704,3536171267039903162,8620784651436296048,15838019818970906039,16086218484637103884,15827053939409338049,2522068778657843115,2158168943375682226,13817570532371592132,12517767315241810087,1215885097928026807,9288025593431004203,8289780784233837403,12695071259247512747,13262216395847970296,611236908004062005,4049635466326190002,15819941151371031419,5418638704343206091,13236713934782914353,2158452504609808199,2158035520663445405,16099941843092145262,16136729495421713714,12156205307696821026,17802154124444316383,4230911637062900611,2178529165176922059,580384581596608271,4391536544133723043,13311377764072030943,3312132556832605373,14628547495847989508,8138861805119292127,16117571571700068531,3710436076303630033,8139331704313803231,17943150014771163615,13020101286067163181,12839193140386737648,3797558349693434635,16071110597719179280,15122818559389991490,8866705986691145215,845410886585545740,840778074172296123,12912765182278140104,9058950843273525175,4818636315498705715,4049647230576883506,13306149179222859258,3544465723697106107,1359859579875170544,988307778468851191,8633927482954160375,16275813468957646327,17428738758628209529,17428859218274798452,3311605958620229119,3545141538184804225,15814164551306502005,3312169519337767883,14391948013246816324,10067809793924587329,17916718620084123611,12883440302645478157,10168559721002503674,13262075462486712799,16105455967504153788,12373652944890753570,258076945668999]) lr_cfg (fun _ => qh0 0 lr_T 8) (fun _ => lr_l_1_7) rfl lr_n_1_7 rfl rfl (by decide +kernel)
def lr_d_1_8 : LLN := ((lr_d_1_8_0 ++ lr_d_1_8_1) ++ (lr_d_1_8_2 ++ lr_d_1_8_3))
theorem lr_l_1_8 : dx0 1 lr_T 8 lr_d_1_8 := (kh0 (kh0 lr_l_1_8_0 lr_l_1_8_1) (kh0 lr_l_1_8_2 lr_l_1_8_3))
def lr_x_1_8 := p9 lr_d_1_8
theorem lr_n_1_8 : 47 = lr_d_1_8.length := rfl
def lr_d_1_9 : LLN := [[w103,w0,w1,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_1_9 : dx0 1 lr_T 9 lr_d_1_9 := vc0 (nl_not := 0) (nl_bin := 47) (next_not := []) (next_bin := lr_d_1_8) (nx_not := []) (nx_bin := lr_x_1_8) (gx0 lr_P 68 [4825519816935993435,17599788341697847057,13092652345195257651,15401140663602566583,17850597656322489560,1126457425737251664,13113689379778056444,12374504158013566891,12370222638106276655,32831]) lr_cfg (fun _ => qh0 0 lr_T 9) (fun _ => lr_l_1_8) rfl lr_n_1_8 rfl rfl (by decide +kernel)
def lr_d_2_4 : LLN := [[w60,w74,w2,w75,w7],[w60,w36,w56,w38,w76],[w60,w36,w56,w78,w76],[w60,w36,w79,w2,w56],[w60,w36,w2,w75,w56],[w60,w82,w7,w38,w76],[w60,w79,w2,w82,w7],[w60,w2,w82,w83,w76],[w60,w2,w82,w75,w7],[w60,w2,w85,w86,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_4 : dx0 2 lr_T 4 lr_d_2_4 := vc0 (nl_not := 37) (nl_bin := 0) (next_not := lr_d_1_4) (next_bin := []) (nx_not := lr_x_1_4) (nx_bin := []) (gx0 lr_P 50 [9007264525572951213,66775323500355005,57580256805010429,1364815027450739215,2291208714028495088,14361499012875]) lr_cfg (fun _ => lr_l_1_4) (fun _ => qh0 2 lr_T 3) lr_n_1_4 rfl rfl rfl (by decide +kernel)
def lr_x_2_4 := p9 lr_d_2_4
theorem lr_n_2_4 : 10 = lr_d_2_4.length := rfl
def lr_d_2_5_0 : LLN := [[w0,w60,w25,w3,w71,w62],[w0,w60,w36,w25,w71,w62],[w60,w2,w25,w3,w190,w7],[w0,w106,w36,w25,w7,w62],[w60,w1,w25,w3,w190,w7],[w0,w60,w25,w3,w107,w62],[w0,w60,w108,w25,w107,w62],[w60,w25,w3,w190,w7],[w0,w111,w108,w25,w7,w62],[w0,w60,w2,w49,w71,w62],[w0,w60,w2,w3,w112,w62],[w60,w2,w75,w3,w49,w7],[w1,w113,w74,w2,w7,w62],[w60,w1,w2,w75,w49,w7],[w60,w113,w74,w2,w7,w62],[w0,w60,w2,w114,w7,w62],[w0,w60,w2,w49,w112,w62],[w0,w60,w74,w2,w112,w62],[w0,w60,w74,w7,w38,w62],[w0,w60,w74,w67,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_0 : dx0 2 lr_T 5 lr_d_2_5_0 := vc0 (nl_not := 286) (nl_bin := 10) (next_not := lr_d_1_5) (next_bin := lr_d_2_4) (nx_not := lr_x_1_5) (nx_bin := lr_x_2_4) (gx0 lr_P 132 [15135428262624365264,15911295208652802232,18230795729723379713,17440769622126162464,3098701128008250448,1364592719938368619,2315677736764485872,13925167487261848050,2364421756190461132,2235420392402203120,17447159292530539268,17357139106629808338,17559850507474844656,11337778]) lr_cfg (fun _ => lr_l_1_5) (fun _ => lr_l_2_4) lr_n_1_5 lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5_1 : LLN := [[w0,w60,w2,w117,w7,w62],[w60,w2,w75,w49,w7],[w0,w119,w74,w2,w7,w62],[w1,w74,w2,w75,w7,w62],[w0,w274,w74,w2,w7,w62],[w1,w2,w49,w7,w120,w62],[w60,w2,w3,w56,w121,w76],[w60,w36,w2,w7,w56,w76],[w60,w2,w3,w56,w38,w76],[w60,w79,w2,w3,w7,w56],[w1,w36,w56,w38,w62,w76],[w1,w2,w3,w56,w200,w62],[w0,w196,w1,w36,w38,w62],[w0,w60,w36,w56,w38,w62],[w0,w60,w2,w123,w56,w62],[w60,w2,w75,w3,w7,w56],[w60,w2,w3,w190,w7,w56],[w0,w1,w36,w125,w38,w62],[w0,w1,w2,w7,w127,w62],[w1,w2,w3,w56,w120,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_1 : dx0 2 lr_T 5 lr_d_2_5_1 := vc0 (nl_not := 286) (nl_bin := 10) (next_not := lr_d_1_5) (next_bin := lr_d_2_4) (nx_not := lr_x_1_5) (nx_bin := lr_x_2_4) (gx0 lr_P 144 [59096902890734064,3388023328332718292,9280806955238032319,937313321776107693,2252628854232269119,2315964959965578166,14263814005126872832,15947090081210236960,4976722830610666677,17294866276354863360,4351585688805727570,10313395979572678255,11190272925962928132,115957759381274640,21021818626]) lr_cfg (fun _ => lr_l_1_5) (fun _ => lr_l_2_4) lr_n_1_5 lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5_2 : LLN := [[w60,w1,w36,w2,w56,w76],[w60,w1,w79,w2,w3,w56],[w60,w2,w129,w3,w56,w76],[w60,w2,w3,w56,w130,w76],[w60,w36,w2,w56,w76],[w60,w131,w2,w3,w56,w76],[w60,w2,w3,w56,w78,w76],[w60,w79,w2,w3,w56],[w60,w2,w279,w3,w56],[w1,w36,w56,w78,w62,w76],[w1,w36,w79,w2,w56,w62],[w1,w36,w2,w125,w56,w76],[w133,w2,w3,w56,w62,w76],[w1,w2,w3,w56,w135,w76],[w1,w79,w2,w3,w125,w56],[w1,w2,w279,w3,w125,w56],[w1,w3,w56,w136,w62,w76],[w1,w3,w125,w56,w136,w76],[w1,w2,w125,w56,w142,w76],[w1,w3,w56,w137,w62,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_2 : dx0 2 lr_T 5 lr_d_2_5_2 := vc0 (nl_not := 286) (nl_bin := 10) (next_not := lr_d_1_5) (next_bin := lr_d_2_4) (nx_not := lr_x_1_5) (nx_bin := lr_x_2_4) (gx0 lr_P 156 [17435114481905243967,5201378295319371987,8282804848470324284,14573433018803011679,10304799532962535091,4358755664950986485,4612284180926132036,154652083028802884,12965865326158983856,9223793403558876015,17302849623991497149,574313414707670979,11605195766347468566,2396617683912232962,2387173884339220480,18169171712]) lr_cfg (fun _ => lr_l_1_5) (fun _ => lr_l_2_4) lr_n_1_5 lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5_3 : LLN := [[w0,w196,w1,w36,w78,w62],[w1,w113,w36,w2,w56,w62],[w60,w1,w2,w75,w3,w56],[w60,w1,w2,w3,w190,w56],[w60,w113,w36,w2,w56,w62],[w0,w60,w2,w139,w56,w62],[w0,w60,w2,w3,w83,w62],[w0,w60,w36,w2,w83,w62],[w0,w60,w36,w56,w78,w62],[w0,w60,w36,w67,w2,w56],[w0,w60,w2,w140,w56,w62],[w60,w2,w75,w3,w56],[w60,w2,w3,w190,w56],[w0,w106,w36,w2,w56,w62],[w0,w1,w36,w125,w78,w62],[w1,w36,w2,w75,w56,w62],[w0,w1,w2,w56,w127,w62],[w1,w2,w3,w56,w135,w120],[w1,w2,w75,w3,w125,w56],[w1,w2,w3,w190,w125,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_3 : dx0 2 lr_T 5 lr_d_2_5_3 := vc0 (nl_not := 286) (nl_bin := 10) (next_not := lr_d_1_5) (next_bin := lr_d_2_4) (nx_not := lr_x_1_5) (nx_bin := lr_x_2_4) (gx0 lr_P 150 [17294867582293233920,84726600538034147,17294864215272609778,14150032608753372403,5693606899543793411,15447069413813024242,5709215160130990081,14370707150001983492,4612294457453477699,10877356385738460446,13763759899159505664,5692581886118855615,10196332007569077429,144567812945281040,153386357901621423,43232731152]) lr_cfg (fun _ => lr_l_1_5) (fun _ => lr_l_2_4) lr_n_1_5 lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5_4 : LLN := [[w1,w2,w141,w56,w142,w62],[w0,w1,w56,w136,w142,w62],[w60,w1,w2,w82,w7,w76],[w60,w2,w82,w7,w76],[w0,w60,w36,w7,w38,w76],[w0,w60,w36,w79,w2,w7],[w0,w144,w36,w7,w38,w62],[w1,w82,w7,w38,w62,w76],[w1,w79,w2,w82,w7,w62],[w1,w2,w82,w83,w62,w76],[w1,w113,w2,w82,w7,w62],[w60,w113,w2,w82,w7,w62],[w0,w60,w2,w145,w7,w62],[w0,w60,w2,w146,w71,w62],[w0,w60,w147,w2,w69,w7],[w0,w60,w2,w86,w69,w7],[w0,w60,w67,w2,w3,w71],[w60,w2,w85,w3,w7],[w0,w60,w36,w38,w30,w62],[w0,w60,w2,w82,w71,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_4 : dx0 2 lr_T 5 lr_d_2_5_4 := vc0 (nl_not := 286) (nl_bin := 10) (next_not := lr_d_1_5) (next_bin := lr_d_2_4) (nx_not := lr_x_1_5) (nx_bin := lr_x_2_4) (gx0 lr_P 149 [7490049202092900353,9207885067899115951,5514651150080208903,16845550741482957,2158278167928561551,4269726841539723313,15776565795428597504,17302504367692902861,1287783059743765001,2161184521363442700,197882138808074481,2450977488090558523,12709754034870034911,16750088722051075,14123441547561792703,17698869762307654188,8000573294638997595,11058987]) lr_cfg (fun _ => lr_l_1_5) (fun _ => lr_l_2_4) lr_n_1_5 lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5_5 : LLN := [[w0,w60,w82,w7,w38,w62],[w0,w60,w67,w2,w82,w7],[w0,w60,w2,w82,w83,w62],[w0,w60,w2,w86,w71,w62],[w0,w60,w149,w2,w86,w7],[w0,w60,w36,w71,w38,w62],[w0,w60,w36,w67,w2,w71],[w60,w36,w2,w85,w7],[w0,w60,w36,w2,w75,w7],[w0,w60,w2,w3,w38,w150],[w0,w60,w2,w151,w7,w62],[w0,w106,w2,w82,w7,w62],[w1,w2,w82,w75,w7,w62],[w0,w152,w2,w82,w7,w62],[w0,w1,w2,w82,w7,w153],[w0,w155,w2,w82,w7,w62],[w0,w274,w2,w82,w7,w62],[w0,w106,w36,w7,w38,w62],[w0,w106,w36,w67,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_5_5 : dx0 2 lr_T 5 lr_d_2_5_5 := vc0 (nl_not := 286) (nl_bin := 10) (next_not := lr_d_1_5) (next_bin := lr_d_2_4) (nx_not := lr_x_1_5) (nx_bin := lr_x_2_4) (gx0 lr_P 135 [926473787322605040,292456556377537151,1142154157407678943,16071270276214043103,652753879326505777,16070473629636753823,3755423804625121345,17297418728236870539,4308238862453205904,2366624618677070832,17302975032478936304,2157289136751315705,4681505289718727092,74793235907544272,1099405016890753503,9239984351966261307,167159853273652720,75994944983519]) lr_cfg (fun _ => lr_l_1_5) (fun _ => lr_l_2_4) lr_n_1_5 lr_n_2_4 rfl rfl (by decide +kernel)
def lr_d_2_5 : LLN := ((lr_d_2_5_0 ++ (lr_d_2_5_1 ++ lr_d_2_5_2)) ++ (lr_d_2_5_3 ++ (lr_d_2_5_4 ++ lr_d_2_5_5)))
theorem lr_l_2_5 : dx0 2 lr_T 5 lr_d_2_5 := (kh0 (kh0 lr_l_2_5_0 (kh0 lr_l_2_5_1 lr_l_2_5_2)) (kh0 lr_l_2_5_3 (kh0 lr_l_2_5_4 lr_l_2_5_5)))
def lr_x_2_5 := p9 lr_d_2_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_2_5 : 119 = lr_d_2_5.length := by decide +kernel
def lr_d_2_6_0 : LLN := [[w0,w60,w1,w36,w25,w7,w62],[w0,w60,w1,w67,w25,w3,w7],[w0,w60,w1,w2,w108,w7,w62],[w0,w60,w36,w25,w3,w7,w62],[w0,w60,w36,w25,w7,w62],[w0,w60,w67,w25,w3,w7],[w0,w60,w2,w108,w7,w62],[w0,w60,w2,w183,w3,w7],[w0,w60,w2,w25,w69,w3,w7],[w0,w1,w25,w3,w71,w62],[w0,w1,w36,w25,w71,w62],[w0,w1,w36,w25,w7,w62,w186],[w0,w1,w2,w3,w107,w62],[w0,w1,w2,w108,w107,w62],[w1,w2,w25,w3,w190,w7,w62],[w0,w60,w1,w108,w25,w7,w62],[w0,w60,w1,w183,w25,w3,w7],[w0,w60,w1,w25,w69,w3,w7],[w0,w60,w25,w3,w7,w121,w62],[w0,w60,w108,w25,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_0 : dx0 2 lr_T 6 lr_d_2_6_0 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 250 [11319745286271474384,635072426111647776,30200147638021581,1089310195945894927,1953272910811272437,9570826153292800,18090678345237251140,13957270559478382753,12822874501308068068,12989536912640373760,15055543107395368881,4785535351815426,699565189480182242,6341897444613116176,14046729235007649237,16285034946882272559,76571868174571681,13067851107935149904,385013842469460404,2238022997415632431,1292553779698335775,2242828017585655042,14840187745891327756,1716]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_1 : LLN := [[w0,w60,w108,w25,w7,w62],[w0,w60,w183,w25,w3,w7],[w0,w60,w25,w69,w3,w7],[w0,w1,w25,w3,w107,w62],[w0,w1,w108,w25,w107,w62],[w0,w1,w108,w25,w7,w62,w188],[w1,w25,w3,w190,w7,w62],[w0,w274,w25,w3,w7,w62],[w0,w60,w36,w2,w49,w7,w62],[w0,w60,w74,w2,w3,w7,w62],[w0,w60,w67,w2,w3,w49,w7],[w0,w60,w2,w69,w49,w7],[w0,w60,w2,w3,w265,w7],[w0,w1,w2,w49,w71,w62],[w0,w1,w2,w3,w112,w62],[w1,w2,w75,w3,w49,w7,w62],[w0,w5,w1,w74,w2,w7,w62],[w1,w113,w2,w49,w7,w62],[w0,w60,w1,w74,w2,w7,w62],[w0,w60,w1,w67,w2,w49,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_1 : dx0 2 lr_T 6 lr_d_2_6_1 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 287 [2162250428797959936,1975933507198907439,2449997731472867355,12970396895896945664,18249342163303219208,76568564558736171,11193078216057101856,9736538306114818304,5692581884821499221,2449977555797085181,6196188756290047173,9439582205008216183,147896764793060454,16572805753359889983,483188051800551456,4976198451811188063,9655142325108740,2308292722919924404,7744834747486924610,9159793881053835956,76571868153206159,6170201237306154528,1176863920628760987,153123306747200433,2059542056274981872,670987897309099504,774952296658179631]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_2 : LLN := [[w60,w113,w2,w49,w7,w62],[w0,w60,w2,w129,w49,w7,w62],[w0,w60,w2,w49,w7,w121,w62],[w0,w60,w74,w2,w49,w7,w62],[w0,w60,w74,w2,w7,w62],[w0,w60,w2,w49,w7,w38,w62],[w0,w60,w67,w2,w49,w7],[w0,w60,w2,w265,w49,w7],[w0,w1,w2,w49,w112,w62],[w0,w1,w74,w2,w7,w112,w62],[w0,w1,w74,w2,w112,w62],[w0,w1,w74,w2,w7,w62,w192],[w0,w1,w74,w7,w38,w62],[w0,w1,w74,w67,w2,w7,w62],[w0,w1,w74,w2,w7,w62,w214],[w0,w1,w2,w117,w7,w62],[w0,w1,w2,w49,w7,w195,w62],[w1,w67,w2,w75,w49,w7,w62],[w1,w2,w75,w49,w7,w62],[w0,w271,w2,w49,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_2 : dx0 2 lr_T 6 lr_d_2_6_2 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 266 [8016409673195779318,2307865029536355938,146999226972505584,3387270347969565682,17766444275160326905,12750657788663839574,941183013077589580,3601771136209256831,153131592593653764,4615361884510438464,16335681894541951115,1581293434096872258,179880769452438872,17658896322800498720,12823249538074673272,16426438737662090139,16157658657059352623,16099568283360453873,12757097815801395792,12757870649469327347,2449976892526329859,1177464757352029952,68880002199187488,17294126584618288369,4697119579441335621,4785434357777439,30801265280876578]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_3 : LLN := [[w0,w1,w2,w280,w7,w62],[w0,w274,w2,w49,w7,w62],[w0,w1,w221,w2,w49,w7,w62],[w60,w1,w2,w3,w7,w56,w76],[w60,w2,w3,w7,w56,w76],[w1,w36,w2,w7,w56,w62,w76],[w1,w2,w3,w56,w38,w62,w76],[w1,w79,w2,w3,w7,w56,w62],[w1,w2,w3,w7,w125,w56,w76],[w0,w196,w1,w36,w2,w7,w62],[w0,w196,w1,w2,w3,w38,w62],[w1,w113,w2,w3,w7,w56,w62],[w60,w113,w2,w3,w7,w56,w62],[w0,w60,w2,w3,w56,w121,w62],[w0,w60,w2,w3,w7,w130,w62],[w0,w60,w36,w2,w7,w56,w62],[w0,w60,w2,w3,w56,w38,w62],[w0,w60,w131,w2,w3,w7,w62],[w0,w60,w67,w2,w3,w7,w56],[w0,w60,w2,w69,w3,w7,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_3 : dx0 2 lr_T 6 lr_d_2_6_3 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 205 [2177543212313350400,3459362668896323287,2355960884027692648,2261456824850009984,14636138175633782258,18379132771519915615,16629238743120897,1491008002651578864,1296771950702428192,9223943160452852540,12754230359879585823,144397496125980675,13357395158450160120,10851687193794025210,712406977545786608,4290506203429208207,1968633854396592128,18379074076529441008,17302840415658778449,3386742619493042602,1108319447059215]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_4 : LLN := [[w0,w1,w36,w56,w38,w62],[w0,w1,w36,w2,w7,w125,w62],[w0,w1,w2,w123,w56,w62],[w0,w1,w2,w3,w125,w38,w62],[w0,w1,w2,w3,w56,w195,w62],[w1,w2,w75,w3,w7,w56,w62],[w1,w2,w3,w190,w7,w56,w62],[w0,w274,w2,w3,w56,w62],[w5,w1,w2,w3,w56,w62,w76],[w196,w1,w2,w3,w56,w62,w76],[w60,w1,w2,w3,w56,w62,w76],[w60,w1,w2,w3,w56,w76],[w60,w2,w3,w56,w62,w76],[w60,w2,w3,w56,w76],[w144,w1,w2,w3,w56,w62,w76],[w144,w2,w3,w56,w62,w76],[w1,w36,w2,w56,w62,w76],[w1,w131,w2,w3,w56,w62,w76],[w1,w2,w3,w56,w78,w62,w76],[w1,w67,w2,w3,w56,w62,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_4 : dx0 2 lr_T 6 lr_d_2_6_4 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 286 [10200404682346533120,2254978673833836767,1437972890738737649,18108776159230573328,17294420707992079123,73602542027561192,698409421715140610,4913312793012142593,12390238204297413035,48136584718643713,16610119996710975775,720486888546154801,16097812289071218950,4472601276170902545,13763037844940594678,2447191147956022257,16086964383165849401,16087877391159919137,17596762986033431585,4318954379213397833,4897149345782571487,5712569587383615292,13777684490374298685,13783712646453796884,10934540261954560005,2162769887878200473,17565762082556309308,15489338531053845555,18122224444865773899,3593775676932574149,8015629243115332596,8786558414356562686,18879]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_5 : LLN := [[w1,w79,w2,w3,w56,w62,w76],[w1,w79,w2,w3,w56,w62],[w1,w2,w279,w3,w56,w62],[w1,w2,w3,w125,w56,w62,w76],[w1,w2,w3,w125,w56,w76],[w1,w2,w3,w141,w56,w62,w76],[w0,w5,w1,w36,w2,w56,w62],[w0,w196,w1,w36,w2,w56,w62],[w0,w196,w1,w2,w3,w78,w62],[w1,w113,w2,w3,w56,w62],[w0,w60,w1,w36,w2,w56,w62],[w0,w60,w1,w67,w2,w3,w56],[w0,w60,w1,w2,w69,w3,w56],[w60,w113,w2,w3,w56,w62],[w0,w60,w2,w129,w3,w56,w62],[w0,w60,w2,w3,w56,w130,w62],[w0,w60,w36,w2,w3,w56,w62],[w0,w60,w36,w2,w56,w62],[w0,w60,w131,w2,w3,w56,w62],[w0,w60,w2,w3,w56,w78,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_5 : dx0 2 lr_T 6 lr_d_2_6_5 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 255 [5233090339853770225,2309275545786773780,13102366342749220866,17654130218619827636,17583757154924372679,9029805642437899,78766762520083103,8018132410587546144,1481674374812274173,9187137467879194656,12754334898057131535,9232396889755451395,153125968786038351,6605486075527805936,18266318867556927295,1125645103059574643,4746513825237843714,16099033720743653418,7872819089626893377,16437558393376971038,3405354221483000320,5899469358775529542,239217605736416241,5201442394239786754,5899545216197525611,4581601133203424183,17780016938433569997,17302841115107864358,9223931638970732,18119019457543279]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_6 : LLN := [[w0,w60,w67,w2,w3,w56],[w0,w60,w2,w197,w3,w56,w62],[w0,w60,w2,w69,w3,w56],[w0,w1,w2,w3,w83,w62],[w0,w1,w36,w2,w83,w62],[w0,w1,w36,w2,w56,w62,w186],[w0,w1,w36,w56,w78,w62],[w0,w1,w36,w67,w2,w56,w62],[w0,w1,w36,w2,w125,w56,w62],[w0,w1,w281,w2,w3,w56,w62],[w0,w133,w2,w3,w56,w62],[w0,w1,w2,w140,w56,w62],[w0,w1,w2,w3,w125,w78,w62],[w0,w1,w2,w3,w56,w135,w62],[w0,w1,w2,w3,w56,w135],[w1,w67,w2,w75,w3,w56,w62],[w1,w2,w75,w3,w56,w62],[w0,w1,w67,w2,w3,w125,w56],[w0,w271,w2,w3,w56,w62],[w0,w1,w2,w204,w56,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_6 : dx0 2 lr_T 6 lr_d_2_6_6 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 297 [9570393828160512,2157350617644004420,12970433518936129542,1020980118548332552,76568564335350772,17992938127742672416,11309964733519189378,17992938127759450624,18072664083333553140,14920707707667707421,17474212315164180955,12857578907905239053,9226977589158676217,6552737711503112495,72179962336866123,153123555690381344,21223044532431600,13971729339186806801,7052355679198578163,2157259477202957278,339017296104050678,13022293493788180752,14921750152333609412,17294126584662449935,2157226581357971229,3448874011399026791,8205295011768218937,4785398185198087,5425591934963089442,4483386221527044352,1207]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_7 : LLN := [[w1,w2,w3,w190,w56,w62],[w0,w1,w2,w69,w3,w125,w56],[w1,w2,w3,w125,w141,w56,w62],[w0,w1,w3,w125,w56,w136,w62],[w0,w1,w3,w56,w136,w62],[w0,w1,w2,w125,w56,w142,w62],[w0,w282,w2,w3,w56,w62],[w0,w60,w1,w36,w2,w7,w76],[w0,w60,w1,w79,w2,w3,w7],[w0,w60,w2,w129,w3,w7,w76],[w0,w60,w2,w3,w7,w121,w76],[w0,w60,w36,w2,w7,w76],[w0,w60,w2,w3,w7,w38,w76],[w0,w60,w79,w2,w3,w7],[w0,w60,w2,w279,w3,w7],[w0,w144,w1,w36,w2,w7,w62],[w0,w144,w2,w198,w3,w7,w62],[w0,w144,w2,w3,w7,w199,w62],[w0,w144,w36,w2,w7,w62],[w0,w144,w2,w3,w7,w38,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_7 : dx0 2 lr_T 6 lr_d_2_6_7 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 253 [16068992033194377233,8607884391238044017,3058470817537940395,8205277054707121920,17293858879011484859,6746332216411933,16121715814714843665,13645692789228172160,8205312230737791812,4674455041303590654,16610119996702723569,16068908439338662193,1261534588036182145,9358212084174848479,5350908886242041859,16354401892159245296,18022846860107824896,1102339876529674269,9151454656163623934,9655453409556300302,15572872226850209866,5570673402504552960,2158350719491538756,12735999555867255528,266266660462871218,144142804447731184,145120000047485407,2158791983362547186,5510468579147102825,2344437998021122830,11089497677568]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_8 : LLN := [[w1,w2,w82,w7,w62,w76],[w0,w1,w36,w7,w38,w62,w76],[w0,w1,w36,w79,w2,w7,w62],[w0,w1,w2,w3,w7,w200,w62],[w0,w60,w2,w3,w7,w32,w62],[w0,w206,w1,w36,w2,w7,w62],[w0,w5,w60,w36,w2,w7,w62],[w0,w5,w1,w2,w3,w71,w62],[w0,w5,w1,w2,w82,w7,w62],[w0,w5,w1,w36,w2,w71,w62],[w0,w60,w2,w3,w7,w202,w62],[w0,w26,w1,w220,w2,w7,w62],[w0,w1,w113,w36,w2,w7,w62],[w0,w60,w1,w2,w139,w7,w62],[w0,w1,w2,w86,w3,w7,w62],[w0,w60,w1,w2,w3,w71,w62],[w0,w60,w1,w2,w82,w7,w62],[w0,w1,w36,w2,w86,w7,w62],[w0,w60,w1,w36,w2,w71,w62],[w0,w60,w1,w36,w7,w38,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_8 : dx0 2 lr_T 6 lr_d_2_6_8 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 182 [16113893530901872657,5114615816379149201,1176911712560349114,9216931087301673019,4255984205598495218,9174667586608009695,1881924797332586752,1161975011941761839,16629709089776095,11664041814827856136,4251697674284236982,16071130979132051584,9363153078708209825,13411140282052386289,14357307372313968699,11664045614859149060,801060396111692046,17446964412082008246,4251744522991250205,4256117111061683696,14536048523622424048,17440385128725602058,266181998070700829,8861788085744]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_9 : LLN := [[w0,w60,w1,w36,w67,w2,w7],[w0,w60,w1,w2,w123,w7,w62],[w0,w60,w1,w2,w75,w3,w7],[w0,w60,w1,w2,w204,w7,w62],[w0,w60,w1,w2,w3,w190,w7],[w0,w60,w113,w36,w2,w7,w62],[w0,w60,w2,w3,w7,w205,w62],[w0,w206,w60,w36,w2,w7,w62],[w0,w60,w67,w129,w3,w7],[w0,w60,w2,w139,w7,w62],[w0,w60,w2,w129,w69,w3,w7],[w60,w165,w2,w3,w7,w62],[w0,w60,w207,w3,w7,w62],[w0,w60,w2,w3,w7,w166,w62],[w0,w60,w2,w3,w166,w62],[w0,w60,w36,w2,w146,w7,w62],[w0,w60,w147,w2,w3,w7,w62],[w0,w60,w67,w2,w3,w146,w7],[w0,w60,w2,w69,w146,w7],[w0,w60,w36,w2,w7,w121,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_9 : dx0 2 lr_T 6 lr_d_2_6_9 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 222 [61675952396770800,12816965271782551563,152029404334251791,12687416263916327668,2157788464312082179,6637726365046456396,4574564238193246687,2315004268681942014,13555266164032651743,13969954992662970427,1963571774137272061,18166956580505918276,17415650517434219008,10017899059607908232,2159030994560212736,15122876451605235245,5556867996251205219,12819035772585779712,16077886322738479537,2170744717881378769,16070044836809219572,7276640378688879313,2368081950756769732,2157320927462628848,4612882433122099197,9635578471637471,4264378815271411243,1042149888]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_10 : LLN := [[w0,w60,w208,w2,w3,w7,w62],[w0,w60,w67,w2,w3,w7,w121],[w0,w60,w2,w69,w3,w7,w121],[w0,w60,w2,w82,w3,w7,w62],[w0,w60,w2,w86,w3,w7,w62],[w0,w60,w2,w3,w7,w71,w62],[w0,w60,w2,w3,w71,w62],[w0,w60,w149,w2,w3,w7],[w0,w60,w36,w3,w7,w38,w62],[w0,w60,w36,w67,w2,w3,w7],[w0,w60,w36,w2,w7,w30,w62],[w0,w60,w36,w2,w69,w7],[w0,w60,w36,w2,w82,w7,w62],[w0,w60,w2,w82,w7,w62],[w0,w60,w36,w2,w86,w7,w62],[w0,w60,w36,w2,w7,w71,w62],[w0,w60,w36,w2,w71,w62],[w0,w60,w149,w36,w2,w7],[w0,w60,w36,w7,w38,w62],[w0,w60,w36,w67,w2,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_10 : dx0 2 lr_T 6 lr_d_2_6_10 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 268 [16069408898058952176,2341341802467886561,17302874718932086816,16275730525190135325,16070730794936269995,17158134235205143777,148585660660284187,2242212089924886002,4548066206007095775,3889532255289806765,17428729020884494010,12989775455614803972,8006826131712291911,16070462293009100802,147195880592505073,17428859218255623668,25901186588549132,71809064559899103,2734220092379422571,16073397580447247356,11818253576199668226,16068962170229404767,13187347851600852226,16427164274762051587,17680934552571878988,268530284695277332,3419916581319934687,63100959481335754,17295442933024042482,149427620555981101,5718804012126413344,6692901411928629167,5849602764179693312,5722785528199438187,6659534821817116339,1359947646907899648,12767135477624865721,6881773317986055519,4305773228019742150,247587417166559]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_11 : LLN := [[w0,w60,w36,w67,w2,w7],[w0,w60,w2,w3,w210,w7],[w0,w60,w2,w3,w38,w30,w62],[w0,w60,w2,w123,w7,w62],[w0,w60,w2,w69,w3,w7,w38],[w0,w60,w2,w3,w7,w195],[w0,w60,w2,w3,w7,w212,w62],[w0,w60,w67,w2,w3,w7,w213],[w0,w60,w67,w2,w3,w7,w214],[w0,w60,w2,w75,w3,w7],[w0,w60,w67,w2,w3,w215,w7],[w0,w60,w67,w2,w3,w7,w212],[w0,w60,w67,w2,w3,w7,w30],[w0,w60,w2,w204,w7,w62],[w0,w60,w216,w2,w3,w7,w62],[w0,w60,w2,w3,w7,w150],[w0,w60,w2,w3,w7,w218,w62],[w0,w60,w2,w3,w190,w7],[w0,w60,w2,w69,w3,w219,w7],[w0,w60,w220,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_11 : dx0 2 lr_T 6 lr_d_2_6_11 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 269 [2512729513672236800,2162610587814458289,12804216628539879759,18627874460000758,1020939428722242594,7074574657597963035,4033541875752181792,2450118923423768320,15129683637650192896,2512736670909051322,2512797514635935787,4736980725310562316,2512731575733132100,3310176453084185102,3665650829336174339,3311271764003335666,16429169181296164931,16475292440322855153,8299560386664088817,662837849681297952,2356277582663451138,951068500710917152,3682786906795424672,1008580775025631667,20858853041119268,3311271772054367732,12986118288616336164,3310710889100804786,16087456040672570180,1021188454567904578,12877035067717972031,13164024340094683906,17302975101314195206,454792237]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_12 : LLN := [[w0,w60,w221,w2,w3,w7,w62],[w0,w1,w82,w3,w7,w38,w62],[w0,w1,w36,w2,w71,w62],[w0,w1,w67,w2,w3,w71,w62],[w0,w1,w2,w123,w71,w62],[w0,w1,w2,w71,w62,w213],[w1,w2,w85,w3,w7,w62],[w0,w1,w2,w3,w225,w62],[w0,w1,w67,w2,w3,w7,w186],[w0,w1,w36,w38,w30,w62],[w0,w273,w1,w36,w2,w7,w62],[w0,w273,w36,w2,w7,w62],[w0,w1,w36,w220,w2,w7,w62],[w0,w1,w2,w82,w7,w71,w62],[w0,w1,w2,w82,w71,w62],[w0,w1,w2,w82,w7,w62,w186],[w0,w1,w36,w82,w7,w38,w62],[w0,w1,w82,w7,w38,w62],[w0,w1,w67,w2,w82,w7,w62],[w0,w1,w2,w82,w7,w83,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_12 : dx0 2 lr_T 6 lr_d_2_6_12 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 263 [16069408898064592368,9224150688404192066,59723225638148875,16073430201951160866,1225149754743328322,43727943995875840,11594994625108115473,156716691131964315,1155769648806283424,704045150445117441,892572476145675761,17446945312372101376,356569098562835757,12683175799351430043,11664388606410158093,17559827183968942043,5971492772169917741,5764906622100668931,2186591274912731871,12686810942283269626,13006243089135886083,41990316095377529,11902434441244031416,2886236393257951291,13069364814671736173,17369082900617956857,94459009644414253,15688693381281799937,64502]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_13 : LLN := [[w0,w1,w2,w82,w83,w62],[w0,w1,w2,w82,w7,w62,w222],[w0,w1,w2,w82,w7,w62,w214],[w0,w1,w36,w2,w224,w62],[w0,w1,w2,w7,w71,w62,w186],[w0,w1,w36,w71,w38,w62],[w0,w1,w2,w71,w62,w186],[w0,w1,w36,w67,w2,w71,w62],[w1,w36,w2,w85,w7,w62],[w0,w1,w36,w2,w225,w62],[w0,w106,w1,w36,w2,w7,w62],[w0,w106,w36,w2,w7,w62],[w0,w1,w36,w7,w38,w62,w186],[w0,w1,w36,w67,w2,w7,w186],[w0,w1,w36,w2,w75,w7,w62],[w0,w274,w1,w36,w2,w7,w62],[w0,w274,w36,w2,w7,w62],[w0,w283,w1,w2,w3,w38,w62],[w0,w1,w2,w3,w71,w62],[w0,w1,w2,w3,w38,w150,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_13 : dx0 2 lr_T 6 lr_d_2_6_13 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 266 [16078665605212803328,6135303142521540434,17321652323752087195,9239980201760200237,10746579690476786,4762696303348258,340501583587847666,16068881223991800080,13141270940935226978,7124591393863893705,16841789817639270839,748406324205782194,7124502306455691138,3817482974124593163,7124502264771533397,1061259984804913164,1036636056333411039,16157684503365955056,13082883559225745313,265994469956303281,11215638121731796464,1004307608321593419,8277338699036921699,17296994630882424837,10518472491708690833,13744622466005599162,9232398206427381425,6149843283210207276,3310936283585033562,45948829543]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
def lr_d_2_6_14 : LLN := [[w0,w1,w2,w151,w7,w62],[w0,w1,w2,w3,w7,w120,w62],[w0,w1,w2,w284,w7,w62],[w0,w1,w220,w2,w69,w7,w62],[w0,w273,w2,w285,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_6_14 : dx0 2 lr_T 6 lr_d_2_6_14 := vc0 (nl_not := 709) (nl_bin := 119) (next_not := lr_d_1_6) (next_bin := lr_d_2_5) (nx_not := lr_x_1_6) (nx_bin := lr_x_2_5) (gx0 lr_P 65 [9760108534128709888,16069407543401620821,5062885319094696050,3459807950640515901,12729193385011131192,913579950962837507]) lr_cfg (fun _ => lr_l_1_6) (fun _ => lr_l_2_5) lr_n_1_6 lr_n_2_5 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def lr_d_2_6 : LLN := (((lr_d_2_6_0 ++ (lr_d_2_6_1 ++ lr_d_2_6_2)) ++ ((lr_d_2_6_3 ++ lr_d_2_6_4) ++ (lr_d_2_6_5 ++ lr_d_2_6_6))) ++ (((lr_d_2_6_7 ++ lr_d_2_6_8) ++ (lr_d_2_6_9 ++ lr_d_2_6_10)) ++ ((lr_d_2_6_11 ++ lr_d_2_6_12) ++ (lr_d_2_6_13 ++ lr_d_2_6_14))))
set_option maxRecDepth 16384 in
theorem lr_l_2_6 : dx0 2 lr_T 6 lr_d_2_6 := (kh0 (kh0 (kh0 lr_l_2_6_0 (kh0 lr_l_2_6_1 lr_l_2_6_2)) (kh0 (kh0 lr_l_2_6_3 lr_l_2_6_4) (kh0 lr_l_2_6_5 lr_l_2_6_6))) (kh0 (kh0 (kh0 lr_l_2_6_7 lr_l_2_6_8) (kh0 lr_l_2_6_9 lr_l_2_6_10)) (kh0 (kh0 lr_l_2_6_11 lr_l_2_6_12) (kh0 lr_l_2_6_13 lr_l_2_6_14))))
def lr_x_2_6 := p9 lr_d_2_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_2_6 : 285 = lr_d_2_6.length := by decide +kernel
def lr_d_2_7_0 : LLN := [[w0,w5,w1,w25,w3,w7,w62],[w0,w263,w1,w2,w3,w7,w62],[w0,w26,w1,w2,w25,w3,w7,w62],[w0,w60,w1,w2,w25,w3,w7,w62],[w0,w60,w2,w25,w3,w7,w62],[w0,w1,w36,w25,w3,w7,w62],[w0,w1,w36,w25,w7,w62],[w0,w1,w67,w25,w3,w7,w62],[w0,w1,w2,w108,w3,w7,w62],[w0,w1,w2,w108,w7,w62],[w0,w1,w2,w183,w3,w7,w62],[w0,w1,w2,w25,w69,w3,w7,w62],[w0,w263,w1,w25,w3,w7,w62],[w0,w26,w1,w25,w3,w7,w62],[w0,w60,w1,w25,w3,w7,w62],[w0,w60,w25,w3,w7,w62],[w0,w1,w108,w25,w3,w7,w62],[w0,w1,w108,w25,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_0 : dx0 2 lr_T 7 lr_d_2_7_0 := vc0 (nl_not := 441) (nl_bin := 285) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (gx0 lr_P 562 [6596313311783018752,13149163233819911804,13261975148730126336,7328966037001529285,51342553435650743,5815848510133637903,13117692483234520325,56248656264068192,17135352303747390416,13320470884073038569,15716185893023889601,1088742193536483774,1080901298214211588,4448841183990864772,8463704108204881077,9948203095170158848,18122414222489649079,14473120890821327557,12889501211074448218,153133218450638004,6736365716980125936,1153115794764684500,12734103877533519873,818260570656874101,3860979841660488539,266045530323318133,13814525826608705776,12416618510132444031,13073399605649845323,4785397995737844,6560478844353650444,6560615736865595100,5425618695333042955,4682353280585498640,2306371875660714165,7379086166491000834,51342553435648983,13902614386173401552,14082390793829971384,5014829592307655,8978307670949691426,7477922880501279129,12822363461655185020,3386744306448477952,1108648687127082493,2252284430735364348,4090025128635187636,1080901297771974912,15929079584111680398,6291775740386954067,140139482626199559,13257466454191111032,18023313672067853407,843850791599320113,4934446]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_1 : LLN := [[w0,w1,w183,w25,w3,w7,w62],[w0,w1,w25,w69,w3,w7,w62],[w0,w1,w25,w3,w7,w62,w214],[w0,w26,w1,w2,w49,w7,w62],[w0,w264,w1,w2,w3,w7,w62],[w0,w60,w2,w3,w49,w7,w62],[w0,w1,w36,w2,w49,w7,w62],[w0,w1,w74,w2,w3,w7,w62],[w0,w1,w67,w2,w3,w49,w7,w62],[w0,w1,w2,w3,w49,w7,w62,w269],[w0,w1,w2,w69,w49,w7,w62],[w0,w1,w2,w3,w265,w7,w62],[w0,w5,w1,w2,w49,w7,w62],[w0,w264,w1,w2,w49,w7,w62],[w0,w60,w1,w2,w49,w7,w62],[w0,w60,w2,w49,w7,w62],[w0,w1,w74,w2,w49,w7,w62],[w0,w1,w74,w2,w7,w62],[w0,w1,w2,w49,w7,w38,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_1 : dx0 2 lr_T 7 lr_d_2_7_1 := vc0 (nl_not := 441) (nl_bin := 285) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (gx0 lr_P 602 [9570368001872128,2519700352385387551,5408272620300091892,2233823150573883648,2268802103945681805,540066732930248523,12912427268283826448,813827157392581429,1007435083801247093,6597543656738001220,8459927691920762743,9570223043841792,6590930876190013452,33045234483702619,17383613216059309852,17362139810925976756,12858022204305055531,4806106898727125682,2307020934328007711,6541046856290529282,13813478076330668279,14192268494396300400,7126765550297948672,6588960592183129467,8645563085705554779,9232946854968522140,153140483991928623,4785123313696955,8482392729784044877,14219787288289520743,55720096790806649,4739957757023057932,13219673884576799775,153124453220679354,3935133554668237296,17600312534923375862,10182357428538000397,7454418109187876699,153123558772442966,16795038558245049328,3127555781951909218,7954946481091830,18333872754084019567,13169922165163661797,1005062751161302882,12858022363984060199,10327053026727907138,8607989491782787076,5818541133612407494,1004601815596648307,13257322930110479228,18122414222489649087,18071345376371407557,17677461139837108148,16028139510710722518,2306142138110643702,7880063967387655682,7204007728756056079,5257624478527057935,1029636343]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_2 : LLN := [[w0,w1,w67,w2,w49,w7,w62],[w0,w1,w2,w49,w7,w62,w269],[w0,w1,w2,w265,w49,w7,w62],[w0,w1,w2,w49,w7,w62,w214],[w1,w2,w3,w7,w56,w62,w76],[w0,w5,w1,w2,w3,w7,w56,w62],[w0,w26,w1,w2,w3,w7,w56,w62],[w0,w196,w1,w2,w3,w7,w56,w62],[w0,w196,w1,w2,w3,w7,w62],[w0,w60,w1,w2,w3,w7,w56,w62],[w0,w60,w2,w3,w7,w56,w62],[w0,w1,w36,w2,w3,w7,w56,w62],[w0,w1,w36,w2,w7,w56,w62],[w0,w1,w2,w3,w56,w38,w62],[w0,w1,w131,w2,w3,w7,w62],[w0,w1,w67,w2,w3,w7,w56,w62],[w0,w1,w2,w197,w3,w7,w62],[w0,w1,w2,w69,w3,w7,w56,w62],[w0,w1,w2,w3,w56,w62,w214],[w0,w1,w2,w3,w7,w125,w56,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_2 : dx0 2 lr_T 7 lr_d_2_7_2 := vc0 (nl_not := 441) (nl_bin := 285) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (gx0 lr_P 525 [9570647395995904,17795904520285030463,8462813743318228188,76564964226744335,3700607597048496672,16497621181415784246,3413535008063946999,12423029331877687298,17832501176295552028,2486831565268648100,18329429753053010739,153123568462812035,2291068857347984158,14655554027166365170,12338933647879239727,1201277664332542923,17324985939851739649,7977822911752962352,16999782010585219328,6593480969829814752,6582969317631125163,17295501727079228982,17724548719937978868,34743602927561643,11813469734203422511,17785837207359322431,10310708536942196312,12966630974964560310,6593272077368702004,6291732976903105531,10589053693002321927,18069767922115538872,16482811708640832626,16954657639106295536,2162325960027713919,5430105970817335663,1655853541953063771,6464001048497331275,8019603940678844235,9603139120629236,13006641239936435855,13096110063034006382,145644677709377733,16937171419764129664,8691949625341444108,12344566310547991387,3116210598675068343,16960198560103921664,2486831565268647948,16947748218512716515,1168036882848109547,8408906235405926432,3958070187]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_3 : LLN := [[w0,w1,w2,w3,w7,w125,w62],[w0,w1,w2,w3,w7,w62,w286],[w1,w2,w3,w56,w62,w76],[w0,w5,w1,w2,w3,w56,w62],[w0,w26,w1,w2,w3,w56,w62],[w0,w196,w1,w2,w3,w56,w62],[w0,w60,w1,w2,w3,w56,w62],[w0,w60,w2,w3,w56,w62],[w0,w1,w36,w2,w3,w56,w62],[w0,w1,w36,w2,w56,w62],[w0,w1,w131,w2,w3,w56,w62],[w0,w1,w2,w3,w56,w78,w62],[w0,w1,w67,w2,w3,w56,w62],[w0,w1,w2,w3,w56,w62,w269],[w0,w1,w2,w197,w3,w56,w62],[w0,w1,w2,w69,w3,w56,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_3 : dx0 2 lr_T 7 lr_d_2_7_3 := vc0 (nl_not := 441) (nl_bin := 285) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (gx0 lr_P 570 [1725091825670164736,6988092156496897551,8005136796524984011,8126552841142710468,17651242102401804,7053519387430617105,8434094123808919027,17613512103264518419,12642662019387916165,7275723407271862771,4572102758858971123,14057130126179501311,3419911230138563699,2306371875291684666,7462234121991221250,63602782174112615,2449976975120482527,5432399874467462912,1233431415630294710,16621479487518810624,16962354342259997426,77598445519451382,17768317084379382304,8524027938318117175,3959216213843734198,5731094448872879983,17983541093337276422,8052267150548199830,10316521844443248171,3130034672868042992,3888032545877244148,8482349093971042816,6147261399652891438,8463843110523764405,9538375536985706752,18118244870420922295,12408818636514153311,17697737741944878959,12631321506510269354,6845508945865346747,16135249211199019909,10352771961000424576,1157060885429614416,5425572352903749633,15633320613715614876,16954866197239336876,5469894396070959947,17370387340978229727,13304460141123821348,5040070873866304965,13294473864685288134,4786014988761086,12923974339559358498,3832814744552825653,2458403614887735455,8842175046887038720,6146101782036374471,157097465480218483,8631981521747064048,6103988230598346300,3942088373]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_4 : LLN := [[w0,w1,w2,w3,w125,w56,w62],[w0,w1,w2,w3,w56,w62,w286],[w0,w5,w1,w2,w3,w7,w62,w76],[w0,w60,w1,w2,w3,w7,w62,w76],[w0,w60,w1,w2,w3,w7,w76],[w0,w60,w2,w3,w7,w62,w76],[w0,w60,w2,w3,w7,w76],[w0,w144,w1,w2,w3,w7,w62,w76],[w0,w144,w1,w2,w3,w7,w62],[w0,w144,w2,w3,w7,w62,w76],[w0,w144,w2,w3,w7,w62],[w0,w1,w36,w2,w7,w62,w76],[w0,w1,w2,w3,w7,w38,w62,w76],[w0,w1,w67,w2,w3,w7,w62,w76],[w0,w1,w79,w2,w3,w7,w62,w76],[w0,w1,w79,w2,w3,w7,w62],[w0,w1,w2,w279,w3,w7,w62],[w0,w1,w266,w2,w3,w7,w62],[w0,w270,w1,w2,w3,w7,w62],[w0,w1,w2,w3,w7,w32,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_4 : dx0 2 lr_T 7 lr_d_2_7_4 := vc0 (nl_not := 441) (nl_bin := 285) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (gx0 lr_P 538 [9170720686178570496,13551858680795652339,16089891021971742970,16080653017757185408,17374314919220542993,153123555627494135,16947537112464500784,7998957057446728683,1828186997744682999,8904574136858636320,5692587312686888448,7944338691350832629,17491760749153007325,2449968041361678877,18210755390338561024,3117251921279883656,833007729969957940,4579766849724482080,2440778057854117117,17609670464139206564,3759241379132973883,9185087656189602544,2449977691978348949,6968826286168804352,7113116090422442679,2309659689031252445,14670931599488401410,14684266796323423,9570428883505631,3127362272781531519,14639896145543387638,1153839271130647151,13812449552015309729,8313472287721897903,6627693315651452923,13020109656276228780,9438611376277946638,12367090664976294367,17303088089177076191,1156092796564652317,2017350807595127263,2157997251202663775,15878429630150082594,2458393333022543646,13788627790946712564,2468568483857760312,7083929630464772608,12344566149075463291,153124453217581035,6592256639066720752,13454334242939451004,7070077471647724398,12819034037622538257,2041928777254038378,9493325231788396800,17847966445245013067,5437511246860209079,780]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_5 : LLN := [[w0,w206,w1,w2,w3,w7,w62],[w0,w1,w2,w3,w7,w62,w287],[w0,w5,w60,w2,w3,w7,w62],[w0,w5,w1,w36,w2,w3,w7,w62],[w0,w5,w1,w36,w2,w7,w62],[w0,w5,w1,w2,w3,w7,w62,w214],[w0,w1,w43,w2,w3,w7,w62],[w0,w26,w1,w2,w41,w3,w7,w62],[w0,w1,w2,w3,w7,w202,w62],[w0,w239,w1,w2,w3,w7,w62],[w0,w1,w2,w3,w7,w62,w288],[w0,w26,w60,w2,w3,w7,w62],[w0,w26,w1,w36,w2,w7,w62],[w0,w26,w1,w2,w3,w7,w38,w62],[w0,w26,w1,w2,w7,w62,w213],[w0,w1,w113,w2,w3,w7,w62],[w0,w60,w1,w2,w129,w3,w7,w62],[w0,w60,w1,w2,w3,w7,w121,w62],[w0,w1,w2,w3,w7,w121,w62],[w0,w60,w1,w36,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_5 : dx0 2 lr_T 7 lr_d_2_7_5 := vc0 (nl_not := 441) (nl_bin := 285) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (gx0 lr_P 493 [9570224405607936,7043272163174234124,13488283220454673023,12732532898963600145,4230939124909006759,864728513124897024,7112885171441276575,883582871581125503,6320380003497349148,6625323918349432759,17762442639639175227,9172508613353081721,11237661804229033130,1154669899927326731,8930640397589229809,8624593841447120504,3526447386973657947,4785604336295937,16977703679377408034,17201553612660468571,228816739213463728,13303635635733053280,12731872849771230821,127616704730622826,17514458475107713296,12085188831040713520,3526322543213742860,11529813185525670671,16096347163065752447,127984023039797297,2164682557093785840,816694196679104394,1081649349890039477,372685439326232595,3294979067423457776,17849766557310000754,2450031993250971819,17420743018636500736,7591695215713581331,621315861393405451,7379202823327586751,1927267666114841723,1225114778416914464,16972714455093748224,17071854016039480220,17038783197953649787,2349174500973652859,12084976130977089520,29104906236]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_6 : LLN := [[w0,w60,w1,w36,w2,w7,w62],[w0,w60,w1,w2,w3,w7,w38,w62],[w0,w60,w1,w67,w2,w3,w7],[w0,w60,w1,w2,w3,w7,w62,w269],[w0,w60,w1,w2,w69,w3,w7],[w0,w60,w1,w2,w3,w7,w62,w214],[w0,w60,w113,w2,w3,w7,w62],[w0,w206,w60,w2,w3,w7,w62],[w0,w60,w2,w129,w3,w7,w62],[w0,w239,w60,w2,w3,w7,w62],[w0,w60,w2,w3,w146,w7,w62],[w0,w60,w2,w3,w7,w121,w62],[w0,w60,w36,w2,w3,w7,w62],[w0,w60,w36,w2,w7,w62],[w0,w60,w2,w3,w46,w7,w62],[w0,w60,w2,w3,w7,w38,w62],[w0,w60,w67,w2,w3,w7,w62],[w0,w60,w67,w2,w3,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_6 : dx0 2 lr_T 7 lr_d_2_7_6 := vc0 (nl_not := 441) (nl_bin := 285) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (gx0 lr_P 577 [13519543315770023680,9941472005857418755,5962615251475102796,18431803132517808799,18431772883121029917,13542563754237756445,13886474568164442625,3435003100756846,2450195626321690380,9170162115439555584,899383678599215028,14433787183549389580,11457722068933597686,1237676262310786575,14028715219776138240,13221325996864549366,13165930138386067911,2313515259633516994,2158913601308728816,17582090332476929748,10662661283761484829,12713488807373674863,5899539608474982807,16086860205451763552,7512531268448719441,16083794560925277979,2158296245919941713,4179269831813045093,16114365733789688246,13238245006545894209,17759133648017432049,7608020079323775052,16437559969946279414,11724564306300362598,16285197800600241220,10570718335218806785,5899457255248891435,2158397585992053170,12239192934026309,10313806242668936303,10776871998811676147,17022754221950103663,13410722561872253407,10155809575189892338,17986525890288294650,7662029307241141533,14963422319327465951,12804796918626852342,12011207819346803954,7052545699803603119,9172788986418955191,14470545821685052621,14962259392150344436,3096854729873684985,17417688770431396559,47304408164511676,17703401654693187356,7039885643919072106,1953308980162534171,16581688468549884660,13749478795857895936,13124016098631468529,1998744803530731201,13677180996063796108,17734599308430679537,2450236324254580763,5167386106632467456,17600547486428611252,2158475324025533562,2450089167861964631,5535403565833643008,12990825913153351967,4850903783680449351,17602070638636782047,12812490031965886237,27680251121]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_7 : LLN := [[w0,w60,w2,w3,w7,w62,w269],[w0,w60,w2,w3,w7,w30,w62],[w0,w60,w2,w69,w3,w7,w62],[w0,w60,w2,w69,w3,w7],[w0,w60,w2,w3,w7,w62,w213],[w0,w60,w2,w3,w7,w62,w214],[w0,w1,w2,w82,w3,w7,w62],[w0,w1,w36,w2,w3,w71,w62],[w0,w1,w2,w3,w7,w71,w62],[w0,w1,w2,w3,w71,w62],[w0,w1,w149,w2,w3,w7,w62],[w0,w1,w2,w3,w7,w62,w186],[w0,w1,w36,w3,w7,w38,w62],[w0,w1,w36,w67,w2,w3,w7,w62],[w0,w1,w36,w2,w7,w30,w62],[w0,w1,w36,w2,w69,w7,w62],[w0,w1,w36,w2,w7,w62,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_7 : dx0 2 lr_T 7 lr_d_2_7_7 := vc0 (nl_not := 441) (nl_bin := 285) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (gx0 lr_P 575 [2450124352267607808,10606851237005357824,1979083485308263963,2309064437018925964,13650937991830577154,2157987403076964578,8205307313229573894,13362707039159632566,2792020724777172994,3117697383452852226,2159698440958016356,10022793887514635175,9631850481966848,16087614535920432171,18104236524872842097,17488738788264768696,8205495798657729821,2160726025033152188,2157716814375011558,3108270937378783304,13650937664814364958,9358198737735955121,2515809048759163894,2010608743181685219,16091362636902181802,7655689354135873921,13094035018225775995,13093946587693709183,528983112217746101,9952427460331000080,13063705957573965029,153123555724598105,16958802169750745632,5434991215333075803,813756919282579214,76564685126343851,5428743612401655328,11918769496018737423,11500835119073407455,13020049319028661753,2890736238717695161,43677240922846619,9943985364523676945,14390783480753509723,746682655797178182,4576184093672210704,17538040986007015903,13215846077816362765,16526807338802352,16077290062963747857,11284938806723052177,13383211343639489547,3174487826674332860,5268634946931542940,16075631817995026464,6421555554711721601,3183614379466826208,5425654045547568631,5841176604150382015,11531627234188562911,5814049033782916440,13054898159054009611,2511779201634340878,8755524885522006759,13726862415321078939,29872]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_8 : LLN := [[w0,w1,w36,w2,w82,w7,w62],[w0,w1,w2,w82,w7,w62],[w0,w270,w1,w36,w2,w7,w62],[w0,w1,w36,w2,w7,w71,w62],[w0,w1,w36,w2,w71,w62],[w0,w1,w149,w36,w2,w7,w62],[w0,w1,w36,w2,w7,w62,w186],[w0,w1,w36,w7,w38,w62],[w0,w1,w36,w67,w2,w7,w62],[w0,w1,w36,w2,w7,w62,w214],[w0,w48,w1,w2,w3,w7,w62],[w0,w1,w2,w3,w210,w7,w62],[w0,w289,w1,w2,w3,w7,w62],[w0,w1,w2,w3,w38,w30,w62],[w0,w1,w2,w123,w3,w7,w62],[w0,w1,w2,w123,w7,w62],[w0,w1,w2,w69,w3,w7,w38,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_8 : dx0 2 lr_T 7 lr_d_2_7_8 := vc0 (nl_not := 441) (nl_bin := 285) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (gx0 lr_P 572 [2158632254026617088,11668746969615892649,13267029839093455557,12736106636722864607,6462642744498974911,16828154043764746,13190756884573688287,14243893826450849727,12401502149206740474,17878717517814243067,2157666084907422175,2160426958106522921,2158651289321668681,2161362669337174265,1225028188605556057,11664079072167845676,13742711537099988865,2158549317617634996,12733003883623631721,17370399923902918836,2157822371436636701,5430358046912829514,13806728423879170575,12308060833416660153,10511203186698484149,1225149713193967095,11664439711792504309,7830667226433672568,6598301130918600186,18022846856467328165,18267127347892877853,18071007942240022352,2159073460946262301,9221434691224053129,11105297307434004670,2886236345744875579,18339184520755511519,17357070254471903261,5447119085750921229,9286348745552366350,10511168954011268281,2157523291637605566,16202295580303506362,2159204570682236401,18275515650304576266,16111942120790347594,11605777204838186897,5424900152045461563,2161360179985037291,12733000777672141866,864728512354845876,13221173755982345656,76561977240151226,13261976076943409696,13091754967804894064,135389788797104608,7353083359800590880,5407475475410234235,17446947292913336502,2159956205994773277,11190279564657340218,5340699287736333643,8479438237180383,12233319623211813770,2158549867646659339,76571936642381130,823129705391587872,6647114410477180174,4746595320388956346,9358281378618858739,3106903270728899666,6823728309338079234,1291]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_9 : LLN := [[w0,w1,w2,w3,w7,w195,w62],[w0,w1,w67,w2,w75,w3,w7,w62],[w0,w1,w2,w75,w3,w7,w62],[w0,w1,w67,w2,w3,w215,w7,w62],[w0,w1,w67,w2,w3,w7,w212,w62],[w0,w1,w2,w3,w7,w212,w62],[w0,w1,w67,w3,w7,w62,w269],[w0,w1,w67,w2,w3,w7,w30,w62],[w0,w1,w67,w2,w3,w7,w62,w213],[w0,w1,w67,w2,w3,w7,w62,w214],[w0,w271,w1,w2,w3,w7,w62],[w0,w271,w2,w3,w7,w62],[w0,w1,w2,w204,w3,w7,w62],[w0,w1,w2,w204,w7,w62],[w0,w283,w1,w2,w3,w7,w62],[w0,w1,w216,w2,w3,w7,w62],[w0,w1,w2,w3,w7,w150,w62],[w0,w1,w2,w3,w190,w7,w62],[w0,w1,w2,w69,w3,w219,w7,w62],[w0,w1,w2,w3,w7,w218,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_9 : dx0 2 lr_T 7 lr_d_2_7_9 := vc0 (nl_not := 441) (nl_bin := 285) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (gx0 lr_P 542 [12816976259229683968,9654977678261743811,17585566300571295579,840778584687375901,12816980980097840395,13898069418051755781,2157225389753407479,11177353742266785659,575844407097552328,8205360331873960351,5983627996203171267,12330276361552706231,16073360569670304288,339302551709158321,14636120583312507152,8891441252134405304,13213197070676311759,2503023862825529524,12732814360960545536,17879326646133129396,12816981149800163101,17368708635107721742,3655818182458141,7330647157191475681,5452581565549120358,12926657063457698683,2157226557990502576,17866278960378592012,7045330809862681782,4200533944740329035,2432470808464982859,8891604666815127554,13057988843168048837,4263815863860200276,3522015859449126656,806999704818294261,8205499098933413131,14833875190418231,864728512145258783,13239096024207619512,520761635471324014,2306477286293893392,13123055798615666690,12369992944642891255,13207706152304855963,3170571521349415140,13220154107018723807,3213069793439213429,8842724893889241567,5917731078843316919,8559245152026608095,8984423934239898383,816760246728652726,1178675067892757943,6661351064750267888,16078413765696094293,16999782285948193473,6128008123251554230,46022827179]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
def lr_d_2_7_10 : LLN := [[w0,w1,w2,w69,w7,w62,w213],[w0,w273,w1,w2,w3,w7,w62],[w0,w273,w2,w3,w7,w62],[w0,w1,w220,w2,w3,w7,w62],[w0,w274,w1,w2,w3,w7,w62,w214],[w0,w274,w1,w2,w3,w7,w62],[w0,w274,w2,w3,w7,w62,w214],[w0,w274,w2,w3,w7,w62],[w0,w1,w221,w2,w3,w7,w62],[w0,w1,w2,w290,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_7_10 : dx0 2 lr_T 7 lr_d_2_7_10 := vc0 (nl_not := 441) (nl_bin := 285) (next_not := lr_d_1_7) (next_bin := lr_d_2_6) (nx_not := lr_x_1_7) (nx_bin := lr_x_2_6) (gx0 lr_P 302 [15794127982517293312,14529139782329689890,153123568701468681,8624593665794093248,7456413830000405419,3527179427960010396,12573412176032702976,8321361037629201910,16659036892397404639,16126297286899901682,13325058314147466689,18262623893652381301,9165034950843108327,1810176166069509246,1266066881810432032,814700423750361600,2048775728134847350,17951066751893728950,7148094979605397649,17294821173760879411,18166940363800518545,7439696368478414440,16961056385941012459,16973199661776648118,1225041511745897228,9570304060965087,13276413700736078303,13022922888760490862,16285034945089682096,6519916302828085249,1103546728232203]) lr_cfg (fun _ => lr_l_1_7) (fun _ => lr_l_2_6) lr_n_1_7 lr_n_2_6 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def lr_d_2_7 : LLN := (((lr_d_2_7_0 ++ lr_d_2_7_1) ++ (lr_d_2_7_2 ++ (lr_d_2_7_3 ++ lr_d_2_7_4))) ++ ((lr_d_2_7_5 ++ (lr_d_2_7_6 ++ lr_d_2_7_7)) ++ (lr_d_2_7_8 ++ (lr_d_2_7_9 ++ lr_d_2_7_10))))
set_option maxRecDepth 16384 in
theorem lr_l_2_7 : dx0 2 lr_T 7 lr_d_2_7 := (kh0 (kh0 (kh0 lr_l_2_7_0 lr_l_2_7_1) (kh0 lr_l_2_7_2 (kh0 lr_l_2_7_3 lr_l_2_7_4))) (kh0 (kh0 lr_l_2_7_5 (kh0 lr_l_2_7_6 lr_l_2_7_7)) (kh0 lr_l_2_7_8 (kh0 lr_l_2_7_9 lr_l_2_7_10))))
def lr_x_2_7 := p9 lr_d_2_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_n_2_7 : 195 = lr_d_2_7.length := by decide +kernel
def lr_d_2_8_0 : LLN := [[w0,w1,w2,w25,w3,w7,w62],[w0,w1,w25,w3,w7,w62],[w0,w1,w2,w3,w49,w7,w62],[w0,w1,w2,w49,w7,w62],[w0,w1,w2,w3,w7,w56,w62],[w0,w1,w2,w3,w56,w62],[w0,w1,w2,w3,w7,w62,w76],[w0,w5,w1,w2,w3,w7,w62],[w0,w26,w1,w2,w3,w7,w62],[w0,w60,w1,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_0 : dx0 2 lr_T 8 lr_d_2_8_0 := vc0 (nl_not := 47) (nl_bin := 195) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (gx0 lr_P 536 [6596313311814357248,8961331462832720814,8975037973724429691,4412695355755137803,10444990057503591947,13406950058985589515,21178196233015472,17862886206608637969,12751876201349348500,12957061870349961759,17570742231508959472,9786324060451438641,8607539385100709467,3394716793531232303,13237758773738042620,69771701572600048,2267415865814218615,2449976891604531056,17820482006937025792,17663049531496920882,17311556557569073012,69597947888357139,10168567345129195039,4896734681816163768,16989252625292651191,4543005161315311483,5464835251992701813,8042427187933363979,6866002522824636286,76578167031860733,18410607917755531808,18383557302775914468,17835088160124387317,17844370441313087476,2306142078244550547,16553278677222084610,15966088498532828408,17685469647880440698,3778454054375977907,3557571012638145147,12657269586395722367,69510763445532531,6586691407717597665,2047678462767621878,17767534943107244319,9869217331570744547,6808131977936332022,13020116800937374303,17632085954593337536,2449977099223498756,13237310095224016640,4897455650800369015,13117672890120697663,8896291675594617546,2246300466016825182,45813692267602126,1080901294250719567,8905785041250525691,17996931434509228411,7275117634232737649,18065752034612654975,3390782972456370038,8040599786891569082,6123082454317056457,648168471310114028]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_1 : LLN := [[w0,w60,w2,w3,w7,w62],[w0,w1,w36,w2,w3,w7,w62],[w0,w1,w36,w2,w7,w62],[w0,w1,w2,w3,w46,w7,w62],[w0,w1,w2,w3,w7,w38,w62],[w0,w1,w67,w2,w3,w7,w62],[w0,w1,w2,w3,w7,w62,w269],[w0,w1,w2,w3,w7,w30,w62],[w0,w1,w2,w69,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_1 : dx0 2 lr_T 8 lr_d_2_8_1 := vc0 (nl_not := 47) (nl_bin := 195) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (gx0 lr_P 543 [1080901296949702400,17987932000421007612,6267273441378115522,9203377425949063999,14375429514603462342,18361052367857629950,14519395320553660392,18563188240947710,17679865256998797346,17857608131980343258,17852214219415891723,18430066438236867381,18423993715154136981,13551858695093923593,16221388197761609904,8196374377205642507,269141827807130303,2440946587028762398,17672120458351950322,4610632815009069954,13820579235192156351,2440735451374373364,17631793336445613240,13110506426886848601,818260364920665976,6624996746490734347,1006412801239644939,801202993676094312,13020100837501701035,10245440671766876164,16072796661670969567,13055842595764816768,12718086242729768368,13766112816222302384,7497925687906906295,1056950958369475339,10083765653978418699,11292759232332553995,1153115819648683691,139613925163393265,17596090804747959752,18316101188922921757,13934098158423329555,5695939776948757744,10342509462065312952,12343090732464128205,7637561669742098879,9940775607250668299,54920557408411404,3462055485268688913,13041878273514438879,2164924149540451507,17939331875506490874,13236286558683394227,11460317771840878048,12919432097984016570,153123555573283504,8623174333762826784,8843582530121754459,14415457872894458783,17849729852986433015,8578982681112524761,1155018556203252407,15127593506807345153,17679862266909387896,12075274712017500091,3203602414350724108,1287802023275596908,8196358617904641444,17001874424712625964,699232384885]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8_2 : LLN := [[w0,w1,w2,w3,w7,w62,w213],[w0,w1,w2,w3,w7,w62,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_8_2 : dx0 2 lr_T 8 lr_d_2_8_2 := vc0 (nl_not := 47) (nl_bin := 195) (next_not := lr_d_1_8) (next_bin := lr_d_2_7) (nx_not := lr_x_1_8) (nx_bin := lr_x_2_7) (gx0 lr_P 122 [3296405129875427584,8827300583000751730,17814409561895629647,8268459072931988509,4746639745411041871,13202953046501821306,283729113004377978,3683745747739554344,12912744798312865692,13455007785301274421,2160392873120303354,12084253042619310020,12953229915959113119,14099286851532889598,16129531911673]) lr_cfg (fun _ => lr_l_1_8) (fun _ => lr_l_2_7) lr_n_1_8 lr_n_2_7 rfl rfl (by decide +kernel)
def lr_d_2_8 : LLN := (lr_d_2_8_0 ++ (lr_d_2_8_1 ++ lr_d_2_8_2))
theorem lr_l_2_8 : dx0 2 lr_T 8 lr_d_2_8 := (kh0 lr_l_2_8_0 (kh0 lr_l_2_8_1 lr_l_2_8_2))
def lr_x_1_9 := p9 lr_d_1_9
theorem lr_n_1_9 : 1 = lr_d_1_9.length := rfl
def lr_x_2_8 := p9 lr_d_2_8
theorem lr_n_2_8 : 21 = lr_d_2_8.length := rfl
def lr_d_2_9 : LLN := [[w0,w1,w2,w3,w7,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lr_l_2_9 : dx0 2 lr_T 9 lr_d_2_9 := vc0 (nl_not := 1) (nl_bin := 21) (next_not := lr_d_1_9) (next_bin := lr_d_2_8) (nx_not := lr_x_1_9) (nx_bin := lr_x_2_8) (gx0 lr_P 47 [13094406132661752064,15401140663602566583,8881370868623981784,17658468595246529451,2520361786447835028,3601398727395975083]) lr_cfg (fun _ => lr_l_1_9) (fun _ => lr_l_2_8) lr_n_1_9 lr_n_2_8 rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr_root : rx0 2 (W lr_T) 9 theInputs.toFinset := jc0 lr_l_2_9 (by decide +kernel)

def T_raw : Nat := 3689347987906996986
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [11, 5]⟩, ⟨.not, [13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [16, 12]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := rc0 wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact rp0 (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 4) (p1 := 12) (p2 := 13) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 9; exact stop_L) lr_root h hlt

end PEqualNP.Outside.V_meta_130608__k12

theorem PEqualNP.Outside.V_meta_130608__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689347987906996986 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689347987906996986 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130608__k12.upper, PEqualNP.Outside.V_meta_130608__k12.lower⟩
