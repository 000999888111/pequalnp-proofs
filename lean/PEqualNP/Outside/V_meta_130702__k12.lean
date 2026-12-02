import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130702__k12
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
theorem k0 {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem k3 {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact k0 h
  · exact h
def k4 (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (k4 d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [k4, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [k4, bit, ite_true, BitVec.getLsbD_or]]
theorem k5 (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (k4 d a b) = bin e (nrm true a) (nrm true b) := by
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
  | .and => xs.foldr (k4 false) one
  | .or => xs.foldr (k4 true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def k6 (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := k6 w (nrm u v)
private lemma k7 (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply q5 <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma k8 : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : k6 w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def k9 (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma z4 {u w a b} (d : Nat) (hd : allowed u d) (ha : k6 w a) (hb : k6 w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    k6 w (bin d a b) ∨ k9 u w (bin d a b) := by
  have rz : k6 w zero := Or.inr (fun h => h.1 rfl)
  have ro : k6 w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := k7 a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := k7 b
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
theorem z5 (a : Sig) : nrm true a ≠ one := by
  intro h
  have := q7 a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem z6 {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (k4 d a b) ∨ k9 u w (nrm u (k4 d a b)) := by
  cases u
  · have e : k4 d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := z4 (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [q6] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := k5 d a b
    unfold Repr
    rw [eq]
    exact z4 e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨z5 a, z5 b⟩)
theorem z7 {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := k3 hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma z8 {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact z7 (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem z9 {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [q9]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma v0 (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ k9 u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (k4 d) (if d then zero else one)) ∨
      k9 u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (k4 d) (if d then zero else one))) := by
    have unit (v : Sig) : k4 d v (if d then zero else one) = v := by
      apply q5
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (z7 (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (z8 w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact z6 d (z8 w i) (z8 w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact z7 (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, k8]))
    | cons i l => exact z9 (z8 w i)
private lemma v3 {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : k6 w z ∨ (c = 1 ∧ k9 u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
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
private lemma v4 {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := v0 u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : k6 (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ k9 u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := v3 ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma v5 (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma v6 (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, v5]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (k4 false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (k4 true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma v7 (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, v6 i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def v8 {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if v8 a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def v9 {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ v8 v ∨ (u = true ∧ inv v ∈ pool)
def j0 {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, v9 u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ v9 u bank a ∧
      v9 u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : v9 u bank a) (hb : v9 u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : v9 u bank a)
      (hb : v9 u bank b), motive p bank h →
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
theorem j1 {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem j2 {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem j3 {R} {a : Wire R} (h : v8 a) : v8 (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem j4 {R} (a : Wire R) : cost (inv a) = cost a := by
  have : v8 (inv a) ↔ v8 a := ⟨fun h => inv_inv' a ▸ j3 h, j3⟩
  by_cases h : v8 a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬v8 (inv a) from fun x => h (this.mp x), ite_false]
theorem j5 {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : v9 u bank a) : v9 u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (j3 h))
  · exact Or.inl h
theorem j6 {R} {a b : Wire R} (op) (h : v8 a) (g : v8 b) : v8 (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem j7 {R u} (op) {a b : Wire R} {bank}
    (h : v8 a ∨ v8 b) (ha : v9 u bank a) (hb : v9 u bank b) : v9 u bank (combine op a b) := by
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
theorem j8 {R u} {bank v} (w : Wire R) (h : v9 u bank v) : v9 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem j9 {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : v9 u bank a) (hb : v9 u bank b) :
    ∃ q next, Reach u roots q next ∧ v9 u next (combine op a b) ∧
      (∀ v, v9 u bank v → v9 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : v8 a ∨ v8 b
  · refine ⟨p, bank, hp, j7 op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : v8 a <;> by_cases cb : v8 b
    · simp only [cost, ca, cb, j6 op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬v8 a := fun h => c (Or.inl h)
    have cb : ¬v8 b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => j8 _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem y0 {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : v9 u bank a) (hb : v9 u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ v9 u bank x ∧ v9 u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, j5 hu hb, rfl, j4 b⟩
  · exact ⟨false, inv a, b, rfl, j5 hu ha, hb, j4 a, rfl⟩
theorem y1 {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : v9 u bank a) (hb : v9 u bank b) :
    ∃ q next, Reach u roots q next ∧ v9 u next (comb d a b) ∧
      (∀ v, v9 u bank v → v9 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := y0 hd ha hb
  rw [e, ← cx, ← cy]
  exact j9 roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem y2 {R u} {goal : Wire R} (nc : ¬v8 goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : j0 u bank ws) :
    ∃ q next, Reach u roots q next ∧ v9 u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : j0 u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := y1 roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : j0 u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := j2 a (kept kb b rest) ka
    have hlen' := j2 b rest kb
    rw [j1] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [j1, j1]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem y3 (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem y4 (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem y5 (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem y6 (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem y7 {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem y8 {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem y9 (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma x0 (a b : Sig) (U : Finset Sig) :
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
theorem x1 {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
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
    have bm := y8 kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := y8 ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [y9, y9, er]
      exact x0 a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, y7, y7, y6] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem x2 (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← y3 (neg (table f)), y5, y4]
theorem x3 (d : Bool) (f g : Wire Row) : table (combine d f g) = k4 d (table f) (table g) := by
  apply q5; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem x4 {u} {bank : List (Wire Row)} {a} (h : v9 u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply z7
    cases b
    · exact Or.inl (q5 fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (q5 fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := x2 a
    refine Or.inl ?_
    rw [← q9, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem x5 {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, x3] at sub
    have rep := z6 d (x4 ha) (x4 hb)
    obtain ⟨k', S', hk, run', sub'⟩ := v3 (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def x6 (a : Sig) : Bool := !(bit 0 a)
theorem x7 {u} {w : List Sig} (h : w.all x6 = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact q8 (by have hw := List.all_eq_true.mp h a ha; simp only [x6, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem x8 {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : x6 T = true) (nR : roots.all x6 = true)
    (h : Reach u (roots.map observe) p bank) (hit : v9 u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := x4 hit
  rw [y3] at hm
  unfold Repr at hm
  rw [q8 (by simp only [x6, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := x5 h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, y3, List.map_id']
  rw [e, x7 nR] at hs
  exact hs
theorem x9 {u T k S} (h : Live u T k S) {r s : Row}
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
theorem h6 {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := x9 h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem h7 {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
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
def h8 (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → v9 u bank (observe T) → L ≤ p
def h9 (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def g0 (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem g1 {u roots T L} (hp : proper T) (nT : x6 T = true) (nR : roots.all x6 = true)
    (essential : ∀ a ∈ roots, g0 T roots a)
    (noRun : h9 u T L roots.toFinset) : h8 u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := x8 hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact h6 run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem g2 {v : Sig} (hv : proper v) : ¬v8 (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply z7
    cases b
    · exact Or.inl (q5 fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (q5 fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def g3 (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem g4 (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem g5 (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def g6 (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem g7 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem g8 (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem g9 (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem f0 (w p : Nat) : g6 w (Nat.pow 2 p) = w.testBit p := by
  unfold g6
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [g7, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [g7, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply q5; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact g7 a b _
  by_cases h1 : o = 1
  · subst h1; exact g8 a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [g9, g7]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [g9, g7]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem f1 (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem f2 : W full = one := by
  apply q5; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem f3 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def f4 (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := h8 u (f4 R) (W T) L
def f5 (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (f4 R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev f6 (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ x6 (W T) = true ∧ (f4 R).Nodup ∧ (f4 R).all x6 = true ∧
  (∀ a ∈ f4 R, g0 (W T) (f4 R) a) ∧ proper (W T)
theorem f7 {T R E} (h : f5 T R E = true) : f6 T R := by
  simp only [f5, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ f4 R, g0 (W T) (f4 R) a := by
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
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [x6, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [x6, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem f8 {u T R E K} (hB : f5 T R E = true) (h : h9 u (W T) K (f4 R).toFinset) :
    LowN u R T (K + 1) := by
  have b := f7 hB
  exact g1 b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem f9 : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def c6 (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem c7 {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem c8 {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (c6 ws a b d ka kb).length ≤ cap →
      h9 u T (cap - 1) (c6 ws a b d ka kb).toFinset) :
    h9 u T cap ws.toFinset := by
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
      rw [show rest = (ws.erase a).erase b by rfl, c7 (hn.erase _) b, c7 hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [y9, y9, er, he, her]
      exact x0 a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := y8 kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (c6 ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, y8 ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (c6 ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := q4 tail
    have len : (c6 ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def c9 (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem p4 (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((c9 rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [c9, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem p5 (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (c9 rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [c9, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ c9 rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [c9, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem p6 {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((c9 rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((c9 rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [p4, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, p5]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem p7 : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (p7 h)
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def p8 (l : List α) : List (List α) := grp16 16 [] l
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
theorem p9 {l b : List α} {x : α} (hb : b ∈ p8 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def m5 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem m6 {l : List α} {i : Nat} {x : α} (h : m5 (p8 l) i = some x) : x ∈ l := by
  unfold m5 at h
  cases hb : nth (p8 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact p9 (p7 hb) (p7 h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem m7 {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
theorem m8 {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := m7 h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => f3 (h2 x hx) (h2 y hy) e⟩
def m9 (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, h9 u (W T) k (s.map W).toFinset
theorem r5 (u T k) : m9 u T k [] := fun _ h => by cases h
theorem r6 {u T k D1 D2} (h1 : m9 u T k D1) (h2 : m9 u T k D2) : m9 u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma r7 {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact f2))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem r8 {u R T E K W'} (hB : f5 T R E = true) (hI : m9 u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply f8 hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [f4, List.map_map, Function.comp_def] using this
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
    (nc : ¬v8 (r9 rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : j0 u bank (ws.map (r9 rows)))
    (hl : ∀ q bs, Reach u roots q bs → v9 u bs (r9 rows goal) → L ≤ q) :
    L + mass (ws.map (r9 rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := y2 nc (d2 rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev d4 := Nat × Nat × List Nat × Bool
def d5 (u : Bool) (R : List Nat) (T : Nat) (s : d4) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ f4 R, v9 u (roots.map observe) (r9 f (observe a))) ∧
    ¬v8 (r9 f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → v9 u bank (r9 f (observe (W T))) → s.2.1 ≤ p) ∧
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
    rw [d8, ih _ _ hni, g8, d9, decide_eq_false hne, Bool.and_false, Bool.or_false]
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
      rw [kq0 vs _ _ v hv_not, g8, d9, hw v (List.mem_cons_self ..), g5, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [d8, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [g8, d9, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def vq0 (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  d6 vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := d8 vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem jq0 {u R T E R' E' G d L vs w flip} (_hB : f5 T R E = true) (hB' : f5 G R' E' = true)
    (hL : LowN u R' G L) (h : vq0 u R T R' G d vs w flip = true) : d5 u R T (d, L, vs, flip) := by
  have b' := f7 hB'
  simp only [vq0, g4, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := d7 hnd
  let f : Row → Row := fun r => ⟨d8 vs w r.val, qq0 vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ f4 R, v9 u ((f4 R').map observe) (r9 f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : r9 f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, f9 ⟨vs[j], hi6⟩ (f r), f9 ⟨j, hj6⟩ r]
        exact zq0 vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : r9 f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, f9 ⟨i, hi6⟩ (f r)]
        exact kq0 vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, f4 R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : r9 f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact g2 b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : r9 f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => g2 b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact j3 hc)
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
      have ha' := j5 hu ha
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
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, v9 u bank (RF f v)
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
  · have c : v8 (RF f v) := by
      rw [← gq0 dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, fq0]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, cq0 dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem rq0 {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : v9 u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← gq0 dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, fq0]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, cq0 dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, pq0 dom] at e
    have e' := j5 hu e; rwa [inv_inv'] at e'
theorem dq0 {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : v9 u bank (RF f a)) (hb : v9 u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ v9 u next (RF f (nb o a b)) ∧ ∀ v, v9 u bank v → v9 u next v := by
  obtain ⟨e, he, heq⟩ := f1 u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, y6, d1]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := y0 (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => j8 _ (hP v hv), ?_, fun v hv => j8 _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem qk0 {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : v9 u bank (RF f (P.getD i 0)) := by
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
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => j8 _ (hP v hv)⟩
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
    v9 u bank (RF f v) :=
  rq0 dom hP (by simpa only [av, avD] using h)
theorem xk0 {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), zk0 u d P l acc = some s0 →
      (∀ v ∈ l, v9 u bank (RF f v)) ∧ acc + sumc d l = s0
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
  | cons v l ih => rw [List.map_cons, j1]; exact Nat.add_le_add (mq0 dom v) ih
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
    ¬v8 (r9 f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → v9 u bank (r9 f (observe (W T))) → c.2.1 ≤ p
theorem fk0 {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : jk0 u k rest a b (nb o a b) ka kb c = true) :
    h9 u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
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
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ v9 u bank' (RF f (nb o a b)) ∧
        (∀ v, v9 u bank v → v9 u bank' v) ∧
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
    have supp : j0 u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (r9 f)) := by
      rw [gk0]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), v9 u bank' v := by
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
    have bound := d3 f (x1 run _ nd rfl) nc r1 supp lo
    rw [gk0, j1] at bound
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
  · rw [g8]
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
  rw [g4]
  cases hb : (d8 vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, g8]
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
theorem vz0 {u R T E R' E' G d L vs src dst flip} (_hB : f5 T R E = true) (hB' : f5 G R' E' = true)
    (hL : LowN u R' G L) (h : zz0 u R T R' G d vs src dst flip = true) : d5 u R T (d, L, vs, flip) := by
  have b' := f7 hB'
  simp only [zz0, g4, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := d7 hnd
  let f : Row → Row := fun r => ⟨rk0 vs src dst r.val, dk0 vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ f4 R, v9 u ((f4 R').map observe) (r9 f (observe a)) := by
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
        rw [fe, bit_W, f9 ⟨vs[j], hi6⟩ (f r), f9 ⟨j, hj6⟩ r]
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
        rw [fe, bit_W, f9 ⟨i, hi6⟩ (f r), f9 ⟨js, hjs6⟩ r]
        change (rk0 vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, kz0 vs src dst r.val hndst, ← hs_eq]
        exact zq0 vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, f4 R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
  · cases flip
    · have obs : r9 f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact g2 b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : r9 f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => g2 b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact j3 hc)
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
      have ha' := j5 hu ha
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
    unfold fz0; rw [g8, g8, s1, s2, g7, g7, g7]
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
    (h : h9 u (W T) k ((s.map (permN l)).map W).toFinset) : h9 u (W T) k (s.map W).toFinset := by
  simp only [rz0, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : h9 u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      h9 u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : h9 u (W (fz0 i T)) k ((s.map (fz0 i)).map W).toFinset := by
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
    h9 false (W T) k (l.map W).toFinset := Bool.noConfusion hT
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
  rw [g7, Nat.testBit_two_pow_sub_one]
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
  | m :: ms => Nat.lor (bif g6 w m then blkM else 0) (Nat.mul (dv0 blkM pow2N w ms) pow2N)
theorem qj0 (N w : Nat) : ∀ P : List Nat,
    dv0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, dv0, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := qj0 N w ps
    simp only [List.map_cons, dv0, List.length_cons, Nat.succ_mul, f0]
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
    simp only [List.map_cons, dv0, g8, f0]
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
  | m :: ms => Nat.lor (bif g6 w m then 1 else 0) (Nat.mul (zj0 w ms) 2)
theorem vj0 (w : Nat) : ∀ Q : List Nat, zj0 w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, zj0, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := vj0 w qs
    simp only [List.map_cons, zj0, List.length_cons, Nat.pow_succ, f0]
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
    simp only [List.map_cons, zj0, g8, f0]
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
    h9 uB (W T) k (l.map W).toFinset := by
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
  · obtain ⟨v, hv, hvp, hvq⟩ := h7 run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := x9 run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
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
  bif Nat.blt i n0 then (match m5 cuts i with
    | some c => jk0 u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match m5 kwms (Nat.sub i n0) with
      | some q => kv0 (c9 rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), m5 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := c9 rest a b z ka kb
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
  simp only [mj0, g4, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem dj0 {u R T t k next o rest a b ja jb i} (ht : pj0 u R T t)
    (hn : ∀ s ∈ next, h9 u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ c9 rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : xj0 u k t.cuts.length (t.cuts.length + t.kws.length) next.length (p8 t.cuts) (p8 (t.kws.map qv0)) t.perms (p8 next) rest a b (nb o a b) ja jb i = true) :
    h9 u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold xj0 at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : m5 (p8 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ c9 rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (p7 hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [rz0, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← p4]
          apply dz0 l hsym
          have hsub : (((c9 rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((c9 rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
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
            exact hgen _ (p6 nk)
          have hcard : (s.map W).toFinset.card ≤ (((c9 rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (m6 hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : m5 (p8 (t.kws.map qv0)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← p4]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (m6 hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (c9 rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [p5]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact zv0 (p6 nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : m5 (p8 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact fk0 (ht.1 q (m6 hg)) ho4 nk hi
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
  rw [g8, Bool.or_eq_false_iff] at hm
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
    rw [Bool.cond_false, g7, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, g9, etu, etv']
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
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [g8, Nat.zero_testBit, Bool.or_false]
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
  · rw [g7, fv0 hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [g9, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem by0 (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem gy0 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : pj0 u R T0 t) (hn : ∀ sx ∈ next, h9 u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ c9 (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : qy0 u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : bj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (p8 t.cuts) (p8 (t.kws.map qv0)) t.perms (p8 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    h9 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold bj0 at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : xj0 u k t.cuts.length (t.cuts.length + t.kws.length) next.length (p8 t.cuts) (p8 (t.kws.map qv0)) t.perms (p8 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact dj0 ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact yj0 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem fy0 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : pj0 u R T0 t) (hn : ∀ sx ∈ next, h9 u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : qy0 u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : qy0 u t.mts t.xts kaM [a]) (hkb : qy0 u t.mts t.xts kbM [b])
    (hkz : qy0 u t.mts t.xts kz [nb o a b])
    (hchk : gj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (p8 t.cuts) (p8 (t.kws.map qv0)) t.perms (p8 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    h9 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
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
    have n1 := y8 jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, y8 ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ c9 (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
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
  set cuts := p8 t.cuts
  set kwms := p8 (t.kws.map qv0)
  set nx := p8 next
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
    (ht : pj0 u R T t) (hn : ∀ sx ∈ next, h9 u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : qy0 u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : fj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (p8 t.cuts) (p8 (t.kws.map qv0)) t.perms (p8 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    h9 u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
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
          t.cuts.length (t.cuts.length + t.kws.length) next.length (p8 t.cuts) (p8 (t.kws.map qv0)) t.perms (p8 next)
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
            rw [g7, g7, g8, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [g7, g7]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := r7 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := xy0 (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [g7, g8, g7, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [g8, g8]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else gj0 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (p8 t.cuts) (p8 (t.kws.map qv0)) t.perms (p8 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else gj0 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (p8 t.cuts) (p8 (t.kws.map qv0)) t.perms (p8 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else gj0 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (p8 t.cuts) (p8 (t.kws.map qv0)) t.perms (p8 next)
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
              rw [g7, g7]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := r7 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := hy0 (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [g8, g8]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := r7 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := hy0 (u := true) (z := nb 2 a b) (@yv0 ua ub _ ha.1) (@yv0 va vb _ ha.2.1) (fun i j hi hj => by
              rw [xv0, xv0, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [g9, g7, g9, g7]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := r7 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := hy0 (u := true) (z := nb 3 a b) (@yv0 ub ua _ hb.1) (@yv0 vb va _ hb.2.1) (fun i j hi hj => by
              rw [xv0, xv0, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [g9, g7, g9, g7]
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
theorem ry0 {u R T E t k next s hs hs_out} (hB : f5 T R E = true) (ht : pj0 u R T t)
    (hn : ∀ sx ∈ next, h9 u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (pv0 t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (p8 t.cuts) (p8 (t.kws.map qv0)) t.perms (p8 next) s hs = some hs_out) :
    h9 u (W T) (k + 1) (s.map W).toFinset := by
  have b := f7 hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := m8 ha
    have lt := (m7 ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := f3 (lt x hx) b.1 e; subst this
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
    apply c8 ndW hTm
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (p8 t.cuts) (p8 (t.kws.map qv0)) t.perms (p8 next)
        s [] winfo s (hj0 winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := my0 winfo s [] 0 hs hs_out hfst.symm hwinfo (ky0 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        qy0 u t.mts t.xts kRest (pW ++ bW) →
        fj0 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (p8 t.cuts) (p8 (t.kws.map qv0)) t.perms (p8 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        h9 u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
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
        have h := hlen; unfold c6 at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (c6 (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold c6 kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold c6 at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := q2 hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (q1 hd _ _).symm) fits
      have e : (c6 (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (q0 d) c a) kb ka).toFinset := by
        unfold c6 kidW; rw [W_nb, q1 hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem dy0 {u R T E t k next} (hB : f5 T R E = true) (ht : pj0 u R T t)
    (hn : ∀ sx ∈ next, h9 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    cj0 u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (pv0 t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (p8 t.cuts) (p8 (t.kws.map qv0)) t.perms (p8 next) Ws hs = true →
    m9 u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold cj0 at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (pv0 t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (p8 t.cuts) (p8 (t.kws.map qv0)) t.perms (p8 next) s hs with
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
  f5 T R E = true ∧ pj0 u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = pv0 t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = p8 t.cuts ∧ kwms = p8 (t.kws.map qv0)
theorem zx0 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : f5 T R E = true) (ht : pj0 u R T t)
    (hc : qx0 t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    kx0 u R T E t n0 n1 blkM M N pow2N repM allM PM QM (p8 t.cuts) (p8 (t.kws.map qv0)) := by
  simp only [qx0, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem vx0 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : f5 T R E = true)
    (hc : ∀ c ∈ t.cuts, CutP u R T c)
    (h : (mj0 T t && qx0 t n0 n1 blkM M N pow2N repM allM PM QM) = true) :
    kx0 u R T E t n0 n1 blkM M N pow2N repM allM PM QM (p8 t.cuts) (p8 (t.kws.map qv0)) := by
  rw [Bool.and_eq_true] at h
  exact zx0 hB (rj0 hc h.1) h.2
theorem jx0 {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : kx0 u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : m9 u T k next) (hnl : nl = next.length) (hnx : nx = p8 next)
    (h : cj0 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    m9 u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact dy0 hB ht hI Wpart hs h
def yx0 (cs : List (List Nat)) (i : Nat) : Nat :=
  match m5 cs i with | some v => v | none => 0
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
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := f4 [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem fx0 : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem cx0 (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← fx0, List.map_ofFn]; rfl
theorem px0 : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
theorem mx0 (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (f9 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (f9 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (f9 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (f9 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (f9 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (f9 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (mx0 r)
  rw [he]; exact px0 r
theorem rx0 (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem dx0 (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← v5, v7 _ _ _ (fun g hg => (h g hg).1), cx0]; rfl
def qh0 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem kh0 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (qh0 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [mx0]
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
theorem zh0 (x : Fin 6 → Bool) :
    sample (qh0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [kh0]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem vh0 {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← zh0 x]
  change (C.wires (List.ofFn (sample (qh0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← dx0 C h C.output (qh0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', rx0]
theorem jh0 {T_raw : Nat} {E} (hB : f5 (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := f7 hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (dx0 C legal C.output r).trans ((computes (sample r)).trans (rx0 T_raw r).symm)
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
  have out := z8 (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := v4 (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [x7 b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact h6 run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem yh0 {u : Bool} {T L : Nat} {E} (hB : f5 T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (f7 hB).2.2.1
  have steps := x1 run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := y2 (g2 (f7 hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem xh0 (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem hh0 (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact xh0 g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma bh0 (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
private lemma gh0 (gs : List Gate)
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
private lemma fh0 (gs : List Gate) (h : gs.countP isNot = 1) :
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
private lemma ch0 (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma ph0 (p q : Nat) (hle : p &&& q = p) :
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
private lemma mh0 {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma rh0 (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
def dh0 (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma qb0 {T p0 p1 p2 p3 : Nat} (hnm : dh0 T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [dh0, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  by_contra hlt2
  have hle1 : C.gates.countP isNot ≤ 1 := by omega
  let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
  have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
    intro p hp
    rw [correct]; unfold fOf; have := px0 ⟨p, hp⟩; simp only at this; rw [this]
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      hh0 C.gates (gh0 C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ph0 p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  · have h1 : C.gates.countP isNot = 1 := by omega
    obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := fh0 C.gates h1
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
      hh0 pre (gh0 pre lgpre hpre) (x p0) (x p1) rfl (ph0 p0 p1 h01)
    have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
      hh0 pre (gh0 pre lgpre hpre) (x p1) (x p2) rfl (ph0 p1 p2 h12)
    have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
      hh0 pre (gh0 pre lgpre hpre) (x p2) (x p3) rfl (ph0 p2 p3 h23)
    have l01 : (preW p0).length = (preW p1).length := by
      dsimp only [preW, stepW]; rw [ch0, ch0]; simp only [x, List.length_ofFn]
    have l23 : (preW p2).length = (preW p3).length := by
      dsimp only [preW, stepW]; rw [ch0, ch0]; simp only [x, List.length_ofFn]
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        by_contra hv2t
        have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
        have := rh0 g hgop hpre12 h2t
        change gval p1 = true at this
        rw [hv1] at this; exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        by_contra hv3t
        have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
        have := rh0 g hgop hpre23 h3t
        change gval p2 = true at this
        rw [hv2] at this; exact Bool.noConfusion this
      have hstep23 := mh0 l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply hh0 post (gh0 post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
        rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := rh0 g hgop hpre01 hv1
      have hstep01 := mh0 l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply hh0 post (gh0 post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
        rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
theorem kb0 {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (g3 T) Tp = true)
    (hnm : dh0 T p0 p1 p2 p3 = true)
    (hB : f5 Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : f5 (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := qb0 hnm C legal correct
  have hsum := bh0 C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := jh0 hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact yh0 hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 5497853135693827148
def w1 : Nat := 17361641481138401520
def w2 : Nat := 9838263505978427528
def w3 : Nat := 14757395258967641292
def w4 : Nat := 4919131752989213764
def w5 : Nat := 12297829382473034410
def w6 : Nat := 2459565876494606882
def w7 : Nat := 723401728380766730
def w8 : Nat := 18229723555195321596
def w9 : Nat := 18374966859414961920
def w10 : Nat := 18446462603027742720
def w11 : Nat := 17506321826814554866
def w12 : Nat := 12153149036796881064
def w13 : Nat := 868082074056920076
def w14 : Nat := 12295014589755599520
def w15 : Nat := 17294086455919964160
def w16 : Nat := 18442521884633399280
def w17 : Nat := 67555025218437360
def w18 : Nat := 1080880403494997760
def w19 : Nat := 11574427654092267680
def w20 : Nat := 13889313184910721216
def w21 : Nat := 3472328296227680304
def w22 : Nat := 5787213827046133840
def w23 : Nat := 8102099357864587376
def w24 : Nat := 16204198715729174752
def w25 : Nat := 17216961135462248174
def w26 : Nat := 11577242446809702570
def w27 : Nat := 12297641735351828480
def w28 : Nat := 18374686483949813760
def w29 : Nat := 187647121205930
def w30 : Nat := 71776119077928960
def w31 : Nat := 9799982325021313024
def w32 : Nat := 14757170082422194176
def w33 : Nat := 17798497310884296448
def w34 : Nat := 578721382704613384
def w35 : Nat := 8575134067975061248
def w36 : Nat := 17510275730758500096
def w37 : Nat := 12249977906276641280
def w38 : Nat := 2459715994191571626
def w39 : Nat := 18014662396467015680
def w40 : Nat := 3036176746629212842
def w41 : Nat := 1152640029898506240
def w42 : Nat := 17294102948594384640
def w43 : Nat := 17365598692207165440
def w44 : Nat := 576469548530665472
def w45 : Nat := 578712552251850752
def w46 : Nat := 17867750050775891968
def w47 : Nat := 17938111029669066992
def w48 : Nat := 9799832791439900672
def w49 : Nat := 8646629811587842048
def w50 : Nat := 9838113388281462784
def w51 : Nat := 17940354033390252272
def w52 : Nat := 9261793957447762056
def w53 : Nat := 9838254675525664896
def w54 : Nat := 12297818344407081120
def w55 : Nat := 9259550953726576776
def w56 : Nat := 9838113972397015176
def w57 : Nat := 12297642465496268970
def w58 : Nat := 3038287259199220266
def w59 : Nat := 280375465148160
def w60 : Nat := 4539628425446424576
def w61 : Nat := 11600991167830753280
def w62 : Nat := 4539697694678990592
def w63 : Nat := 11529495424217972480
def w64 : Nat := 4557361348983324672
def w65 : Nat := 11574532107696930720
def w66 : Nat := 720586935663331840
def w67 : Nat := 11721359833942368938
def w68 : Nat := 720575940547051520
def w69 : Nat := 17581771474371280896
def w70 : Nat := 723390690314813440
def w71 : Nat := 11574438692158220970
def w72 : Nat := 11719116830221183658
def w73 : Nat := 18085032171453214960
def w74 : Nat := 144689176128915978
def w75 : Nat := 18229710309516177648
def w76 : Nat := 723392897928004098
def w77 : Nat := 12297679264776069666
def w78 : Nat := 723390733264486410
def w79 : Nat := 2497996591033133738
def w80 : Nat := 18082217421685453040
def w81 : Nat := 3675217672255110912
def w82 : Nat := 14699749187159851008
def w83 : Nat := 14699973487531969536
def w84 : Nat := 2450145114836740608
def w85 : Nat := 11529401965729589760
def w86 : Nat := 12259548201515919906
def w87 : Nat := 17506330657267317498
def w88 : Nat := 13474826163322893056
def w89 : Nat := 12153140206344118432
def w90 : Nat := 1085086035472220160
def w91 : Nat := 216189274838535936
def w92 : Nat := 9847684267636293802
def w93 : Nat := 17577830755976937456
def w94 : Nat := 12657946198299774720
def w95 : Nat := 11577065794804776960
def w96 : Nat := 18085034379066405618
def w97 : Nat := 11574436484545030312
def w98 : Nat := 768438411859724970
def w99 : Nat := 1080863910820577280
def w100 : Nat := 3036035425025272354
def w101 : Nat := 17072843748329581806
def w102 : Nat := 13892690936171643084
def w103 : Nat := 4553983649262010368
def w104 : Nat := 11577253441925982890
def w105 : Nat := 720763587668257450
def w106 : Nat := 2459574706947369514
def w107 : Nat := 3038278428746457634
def w108 : Nat := 4539684500539454208
def w109 : Nat := 768427416743444650
def w110 : Nat := 17361656943020670720
def w111 : Nat := 2459715410076019234
def w112 : Nat := 18085032214402887930
def w113 : Nat := 11574438649208548000
def w114 : Nat := 18446727516610621680
def w115 : Nat := 47851476196393130
def w116 : Nat := 12249790989299875840
def w117 : Nat := 17364456273855836410
def w118 : Nat := 17307597460963651632
def w119 : Nat := 17361652519204354810
def w120 : Nat := 18446726485818470400
def w121 : Nat := 18216212550151634124
def w122 : Nat := 17361376567555522560
def w123 : Nat := 1081144286285725440
def w124 : Nat := 12297652773417781770
def w125 : Nat := 18446742978492890880
def w126 : Nat := 12297828652328593920
def w127 : Nat := 17361640450346250240
def w128 : Nat := 1085102528146640640
def w129 : Nat := 17361657973812822000
def w130 : Nat := 17365863605790044400
def w131 : Nat := 17294087486712115440
def w132 : Nat := 264913582878960
def w133 : Nat := 16909585770002563072
def w134 : Nat := 9151454082924314368
def w135 : Nat := 18446744069414584320
def w136 : Nat := 10304393179985645312
def w137 : Nat := 12297829379609722880
def w138 : Nat := 18446585748330082304
def w139 : Nat := 6845575888801652480
def w140 : Nat := 13835269164735971328
def w141 : Nat := 225176545447116
def w142 : Nat := 12610271374108307200
def w143 : Nat := 11529390970613309440
def w144 : Nat := 3526372316402430192
def w145 : Nat := 3074316605982386858
def w146 : Nat := 9946914504871414282
def w147 : Nat := 4611474907899887616
def w148 : Nat := 7397838219962377898
def w149 : Nat := 16188998835055026346
def w150 : Nat := 2497847057451721386
def w151 : Nat := 4899991162510656512
def w152 : Nat := 154807801253068
def w153 : Nat := 14757240451166388224
def w154 : Nat := 9223512776490647552
def w155 : Nat := 9259542123273814144
def w156 : Nat := 8138128704647753968
def w157 : Nat := 8646761746675007488
def w158 : Nat := 9291067801709084912
def w159 : Nat := 8070573679429316608
def w160 : Nat := 12682330067674640384
def w161 : Nat := 12731870419501494448
def w162 : Nat := 13474975696904305408
def w163 : Nat := 12898506148373639936
def w164 : Nat := 5533882482476993740
def w165 : Nat := 9280934547926319308
def w166 : Nat := 2350914877601620128
def w167 : Nat := 10088217099286645760
def w168 : Nat := 10127624197330734220
def w169 : Nat := 15875430926332779600
def w170 : Nat := 12695841072718327856
def w171 : Nat := 4957412933946328268
def w172 : Nat := 10091594850547567628
def w173 : Nat := 5832250510525092080
def w174 : Nat := 17197820544983690922
def w175 : Nat := 9277556796665397440
def w176 : Nat := 11596945995831746800
def w177 : Nat := 6124988953138320640
def w178 : Nat := 16186184042337591456
def w179 : Nat := 15010726603536781392
def w180 : Nat := 5764695485306654720
def w181 : Nat := 10145638870722317516
def w182 : Nat := 18446550563957985280
def w183 : Nat := 8574984534393648896
def w184 : Nat := 2863311530
def w185 : Nat := 9857404096456984780

def s0_T : Nat := 13599952493558414524
def s0_R : LN := [0,1,2]
def s0_E : L3 := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : f5 s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List d4 := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, d5 true s0_R s0_T s := zNil
def s0_C : List (Nat × L3) := []
def s0_t : Tabs := (s0_C.map (ck0 true s0_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
def s0_PM : LN := [4,8,16,32,128]
def s0_QM : LN := [1,2,64]
def s0_C16 := p8 s0_t.cuts
def s0_K16 := p8 (s0_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : kx0 true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := vx0 s0_B (pk0 s0_Z_ok (by decide)) (by decide +kernel)
def s0_P : LLN := [[0,2,3,1]]
def s0_d_1 : LLN := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : m9 true s0_T 1 s0_d_1 := jx0 (nl := 0) (nx := []) (gx0 s0_P 0 []) s0_cfg (r5 true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := p8 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : LLN := [[w2,w3,w1],[w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : m9 true s0_T 2 s0_d_2 := jx0 (nl := 1) (nx := s0_x_1) (gx0 s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := p8 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : LLN := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : m9 true s0_T 3 s0_d_3 := jx0 (nl := 2) (nx := s0_x_2) (gx0 s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := r8 s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 8680820740569200760
def s1_R : LN := [0,1,2]
def s1_E : L3 := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : f5 s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List d4 := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, d5 true s1_R s1_T s := zNil
def s1_C : List (Nat × L3) := []
def s1_t : Tabs := (s1_C.map (ck0 true s1_Z),[],[[],[0]],[3,5,6],[1,2,7])
def s1_PM : LN := [8,32,64]
def s1_QM : LN := [2,4,128]
def s1_C16 := p8 s1_t.cuts
def s1_K16 := p8 (s1_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : kx0 true s1_R s1_T s1_E s1_t 0 0 7 3 3 8 73 511 s1_PM s1_QM s1_C16 s1_K16 := vx0 s1_B (pk0 s1_Z_ok (by decide)) (by decide +kernel)
def s1_P : LLN := [[0,3,1,2,5]]
def s1_d_1 : LLN := [[w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : m9 true s1_T 1 s1_d_1 := jx0 (nl := 0) (nx := []) (gx0 s1_P 0 []) s1_cfg (r5 true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := p8 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : LLN := [[w2,w5,w1],[w2,w1],[w6,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : m9 true s1_T 2 s1_d_2 := jx0 (nl := 1) (nx := s1_x_1) (gx0 s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := p8 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : LLN := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : m9 true s1_T 3 s1_d_3 := jx0 (nl := 3) (nx := s1_x_2) (gx0 s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := r8 s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 17795682518166861558
def s2_R : LN := [0,1,2]
def s2_E : L3 := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : f5 s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List d4 := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, d5 true s2_R s2_T s := zNil
def s2_C : List (Nat × L3) := []
def s2_t : Tabs := (s2_C.map (ck0 true s2_Z),[],[[],[0]],[1,2,4,7],[0,3])
def s2_PM : LN := [2,4,16,128]
def s2_QM : LN := [1,8]
def s2_C16 := p8 s2_t.cuts
def s2_K16 := p8 (s2_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : kx0 true s2_R s2_T s2_E s2_t 0 0 3 4 2 4 85 255 s2_PM s2_QM s2_C16 s2_K16 := vx0 s2_B (pk0 s2_Z_ok (by decide)) (by decide +kernel)
def s2_P : LLN := [[0,2,1,3]]
def s2_d_1 : LLN := [[w7,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : m9 true s2_T 1 s2_d_1 := jx0 (nl := 0) (nx := []) (gx0 s2_P 0 []) s2_cfg (r5 true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := p8 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : LLN := [[w5,w1,w8],[w7,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : m9 true s2_T 2 s2_d_2 := jx0 (nl := 1) (nx := s2_x_1) (gx0 s2_P 2 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := p8 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : LLN := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : m9 true s2_T 3 s2_d_3 := jx0 (nl := 2) (nx := s2_x_2) (gx0 s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := r8 s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 16132140022162841568
def s3_R : LN := [0,1,2,3]
def s3_E : L3 := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : f5 s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List d4 := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_Z_ok : ∀ s ∈ s3_Z, d5 true s3_R s3_T s := mk0 (jq0 (w := 1) s3_B s0_B s0_L (by decide +kernel)) (mk0 (jq0 (w := 0) s3_B s1_B s1_L (by decide +kernel)) (mk0 (jq0 (w := 4) s3_B s2_B s2_L (by decide +kernel)) zNil))
def s3_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[])]
def s3_t : Tabs := (s3_C.map (ck0 true s3_Z),[],[],[5,6,9,10,12,15],[1,2,4,13])
def s3_PM : LN := [32,64,512,1024,4096,32768]
def s3_QM : LN := [2,4,16,8192]
def s3_C16 := p8 s3_t.cuts
def s3_K16 := p8 (s3_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : kx0 true s3_R s3_T s3_E s3_t 3 3 15 6 4 16 1118481 16777215 s3_PM s3_QM s3_C16 s3_K16 := vx0 s3_B (pk0 s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_P : LLN := [[0,1,2]]
def s3_d_5 : LLN := [[w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : m9 true s3_T 5 s3_d_5 := jx0 (nl := 0) (nx := []) (gx0 s3_P 15 [16222776601618682336,7713]) s3_cfg (r5 true s3_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := r8 s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 17870274529473853440
def s4_R : LN := [0,1,2,3,4]
def s4_E : L3 := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s4_B : f5 s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List d4 := [(12297829382473034410,6,[1,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_Z_ok : ∀ s ∈ s4_Z, d5 true s4_R s4_T s := mk0 (jq0 (w := 1) s4_B s3_B s3_L (by decide +kernel)) zNil
def s4_C : List (Nat × L3) := [(0,[])]
def s4_t : Tabs := (s4_C.map (ck0 true s4_Z),[],[],[11,13,14,19,21,25,26,31],[3,5,6,9,10,27])
def s4_PM : LN := [2048,8192,16384,524288,2097152,33554432,67108864,2147483648]
def s4_QM : LN := [8,32,64,512,1024,134217728]
def s4_C16 := p8 s4_t.cuts
def s4_K16 := p8 (s4_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : kx0 true s4_R s4_T s4_E s4_t 1 1 63 8 6 64 4467856773185 281474976710655 s4_PM s4_QM s4_C16 s4_K16 := vx0 s4_B (pk0 s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_P : LLN := [[0]]
def s4_d_6 : LLN := [[w5,w3,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : m9 true s4_T 6 s4_d_6 := jx0 (nl := 0) (nx := []) (gx0 s4_P 2 [155616]) s4_cfg (r5 true s4_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := r8 s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 6365935209750747224
def s5_R : LN := [0,1,2]
def s5_E : L3 := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : f5 s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List d4 := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, d5 true s5_R s5_T s := zNil
def s5_C : List (Nat × L3) := []
def s5_t : Tabs := (s5_C.map (ck0 true s5_Z),[],[[]],[3,4,6],[0,1,2,5,7])
def s5_PM : LN := [8,16,64]
def s5_QM : LN := [1,2,4,32,128]
def s5_C16 := p8 s5_t.cuts
def s5_K16 := p8 (s5_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : kx0 true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := vx0 s5_B (pk0 s5_Z_ok (by decide)) (by decide +kernel)
def s5_P : LLN := [[0,1,2,3]]
def s5_d_1 : LLN := [[w5,w11],[w12,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : m9 true s5_T 1 s5_d_1 := jx0 (nl := 0) (nx := []) (gx0 s5_P 0 []) s5_cfg (r5 true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := p8 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : LLN := [[w2,w5,w1],[w6,w5,w1],[w5,w1,w8],[w13,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : m9 true s5_T 2 s5_d_2 := jx0 (nl := 2) (nx := s5_x_1) (gx0 s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := p8 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : LLN := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : m9 true s5_T 3 s5_d_3 := jx0 (nl := 4) (nx := s5_x_2) (gx0 s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := r8 s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 6746495185147944352
def s6_R : LN := [0,1,2,3]
def s6_E : L3 := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : f5 s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List d4 := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(12297829382473034410,4,[3,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_Z_ok : ∀ s ∈ s6_Z, d5 true s6_R s6_T s := mk0 (jq0 (w := 0) s6_B s5_B s5_L (by decide +kernel)) (mk0 (jq0 (w := 2) s6_B s1_B s1_L (by decide +kernel)) (mk0 (jq0 (w := 1) s6_B s5_B s5_L (by decide +kernel)) zNil))
def s6_C : List (Nat × L3) := [(0,[(1,1,2),(0,3,0)]),(1,[]),(0,[]),(2,[]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def s6_t : Tabs := (s6_C.map (ck0 true s6_Z),[],[[]],[5,7,8,11,12],[0,1,3,4,6,9,13,15])
def s6_PM : LN := [32,128,256,2048,4096]
def s6_QM : LN := [1,2,8,16,64,512,8192,32768]
def s6_C16 := p8 s6_t.cuts
def s6_K16 := p8 (s6_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : kx0 true s6_R s6_T s6_E s6_t 6 6 255 5 8 256 4311810305 1099511627775 s6_PM s6_QM s6_C16 s6_K16 := vx0 s6_B (pk0 s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_P : LLN := [[1,3,2,6,0,4,5,7,8,9]]
def s6_d_3 : LLN := [[w14,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : m9 true s6_T 3 s6_d_3 := jx0 (nl := 0) (nx := []) (gx0 s6_P 1 [4]) s6_cfg (r5 true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := p8 s6_d_3
theorem s6_n_3 : 1 = s6_d_3.length := rfl
def s6_d_4 : LLN := [[w5,w3,w15,w1,w9],[w5,w3,w1,w9,w16],[w17,w5,w3,w1,w9],[w18,w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : m9 true s6_T 4 s6_d_4 := jx0 (nl := 1) (nx := s6_x_3) (gx0 s6_P 12 [2619932480288]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := p8 s6_d_4
theorem s6_n_4 : 4 = s6_d_4.length := rfl
def s6_d_5 : LLN := [[w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : m9 true s6_T 5 s6_d_5 := jx0 (nl := 4) (nx := s6_x_4) (gx0 s6_P 18 [144152436147347472,9990942]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := r8 s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 18401988869502336864
def s7_R : LN := [0,1,2,3]
def s7_E : L3 := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : f5 s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List d4 := [(17361641481138401520,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_Z_ok : ∀ s ∈ s7_Z, d5 true s7_R s7_T s := mk0 (jq0 (w := 4) s7_B s2_B s2_L (by decide +kernel)) zNil
def s7_C : List (Nat × L3) := [(0,[])]
def s7_t : Tabs := (s7_C.map (ck0 true s7_Z),[],[],[5,6,9,10,12],[1,2,4,7])
def s7_PM : LN := [32,64,512,1024,4096]
def s7_QM : LN := [2,4,16,128]
def s7_C16 := p8 s7_t.cuts
def s7_K16 := p8 (s7_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : kx0 true s7_R s7_T s7_E s7_t 1 1 15 5 4 16 69905 1048575 s7_PM s7_QM s7_C16 s7_K16 := vx0 s7_B (pk0 s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_P : LLN := [[0]]
def s7_d_4 : LLN := [[w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : m9 true s7_T 4 s7_d_4 := jx0 (nl := 0) (nx := []) (gx0 s7_P 2 [2016]) s7_cfg (r5 true s7_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := r8 s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 18399737035328388952
def s8_R : LN := [0,1,2,3]
def s8_E : L3 := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : f5 s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List d4 := [(14757395258967641292,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_Z_ok : ∀ s ∈ s8_Z, d5 true s8_R s8_T s := mk0 (jq0 (w := 2) s8_B s2_B s2_L (by decide +kernel)) zNil
def s8_C : List (Nat × L3) := [(0,[])]
def s8_t : Tabs := (s8_C.map (ck0 true s8_Z),[],[],[3,4,6,9,10,15],[0,1,2,5,7])
def s8_PM : LN := [8,16,64,512,1024,32768]
def s8_QM : LN := [1,2,4,32,128]
def s8_C16 := p8 s8_t.cuts
def s8_K16 := p8 (s8_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : kx0 true s8_R s8_T s8_E s8_t 1 1 31 6 5 32 34636833 1073741823 s8_PM s8_QM s8_C16 s8_K16 := vx0 s8_B (pk0 s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_P : LLN := [[0]]
def s8_d_4 : LLN := [[w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : m9 true s8_T 4 s8_d_4 := jx0 (nl := 0) (nx := []) (gx0 s8_P 2 [2016]) s8_cfg (r5 true s8_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := r8 s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 16019548313465445968
def s9_R : LN := [0,1,2,3]
def s9_E : L3 := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : f5 s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List d4 := [(18374966859414961920,4,[0,2,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_Z_ok : ∀ s ∈ s9_Z, d5 true s9_R s9_T s := mk0 (jq0 (w := 8) s9_B s2_B s2_L (by decide +kernel)) zNil
def s9_C : List (Nat × L3) := [(0,[])]
def s9_t : Tabs := (s9_C.map (ck0 true s9_Z),[],[],[4,6,9,10,15],[0,1,2,5,7,8,13])
def s9_PM : LN := [16,64,512,1024,32768]
def s9_QM : LN := [1,2,4,32,128,256,8192]
def s9_C16 := p8 s9_t.cuts
def s9_K16 := p8 (s9_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : kx0 true s9_R s9_T s9_E s9_t 1 1 127 5 7 128 270549121 34359738367 s9_PM s9_QM s9_C16 s9_K16 := vx0 s9_B (pk0 s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_P : LLN := [[0]]
def s9_d_4 : LLN := [[w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : m9 true s9_T 4 s9_d_4 := jx0 (nl := 0) (nx := []) (gx0 s9_P 2 [0]) s9_cfg (r5 true s9_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := r8 s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 6944656592455360608
def s10_R : LN := [0,1,2]
def s10_E : L3 := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : f5 s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List d4 := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, d5 true s10_R s10_T s := zNil
def s10_C : List (Nat × L3) := []
def s10_t : Tabs := (s10_C.map (ck0 true s10_Z),[],[[],[0]],[5,6],[1,2,4,7])
def s10_PM : LN := [32,64]
def s10_QM : LN := [2,4,16,128]
def s10_C16 := p8 s10_t.cuts
def s10_K16 := p8 (s10_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : kx0 true s10_R s10_T s10_E s10_t 0 0 15 2 4 16 17 255 s10_PM s10_QM s10_C16 s10_K16 := vx0 s10_B (pk0 s10_Z_ok (by decide)) (by decide +kernel)
def s10_P : LLN := [[0,1,3,2]]
def s10_d_1 : LLN := [[w19,w20],[w21,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : m9 true s10_T 1 s10_d_1 := jx0 (nl := 0) (nx := []) (gx0 s10_P 0 []) s10_cfg (r5 true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := p8 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : LLN := [[w19,w3,w1],[w21,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : m9 true s10_T 2 s10_d_2 := jx0 (nl := 2) (nx := s10_x_1) (gx0 s10_P 2 [16]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := p8 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : LLN := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : m9 true s10_T 3 s10_d_3 := jx0 (nl := 2) (nx := s10_x_2) (gx0 s10_P 4 [4896]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := r8 s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 6341165033837320192
def s11_R : LN := [0,1,2,3]
def s11_E : L3 := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : f5 s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List d4 := [(14757395258967641292,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_Z_ok : ∀ s ∈ s11_Z, d5 true s11_R s11_T s := mk0 (jq0 (w := 2) s11_B s10_B s10_L (by decide +kernel)) zNil
def s11_C : List (Nat × L3) := [(0,[])]
def s11_t : Tabs := (s11_C.map (ck0 true s11_Z),[],[],[11,12,14],[3,4,6,8,9,10,13,15])
def s11_PM : LN := [2048,4096,16384]
def s11_QM : LN := [8,16,64,256,512,1024,8192,32768]
def s11_C16 := p8 s11_t.cuts
def s11_K16 := p8 (s11_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : kx0 true s11_R s11_T s11_E s11_t 1 1 255 3 8 256 65793 16777215 s11_PM s11_QM s11_C16 s11_K16 := vx0 s11_B (pk0 s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_P : LLN := [[0]]
def s11_d_4 : LLN := [[w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : m9 true s11_T 4 s11_d_4 := jx0 (nl := 0) (nx := []) (gx0 s11_P 2 [2016]) s11_cfg (r5 true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := r8 s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 18401778725342429248
def s12_R : LN := [0,1,2,3,4]
def s12_E : L3 := [(0,6,7),(1,4,6),(2,2,6),(3,16,24),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s12_B : f5 s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List d4 := [(17361641481138401520,5,[0,3,1,4],false),(71777214294589695,5,[0,4,1,2],false),(18446462603027742720,5,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_Z_ok : ∀ s ∈ s12_Z, d5 true s12_R s12_T s := mk0 (jq0 (w := 4) s12_B s9_B s9_L (by decide +kernel)) (mk0 (jq0 (w := 0) s12_B s11_B s11_L (by decide +kernel)) (mk0 (jq0 (w := 16) s12_B s7_B s7_L (by decide +kernel)) zNil))
def s12_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[])]
def s12_t : Tabs := (s12_C.map (ck0 true s12_Z),[],[[]],[6,14,21,24,25,26,31],[2,4,5,7,8,9,10,12,15,16,17,18,20,23])
def s12_PM : LN := [64,16384,2097152,16777216,33554432,67108864,2147483648]
def s12_QM : LN := [4,16,32,128,256,512,1024,4096,32768,65536,131072,262144,1048576,8388608]
def s12_C16 := p8 s12_t.cuts
def s12_K16 := p8 (s12_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : kx0 true s12_R s12_T s12_E s12_t 3 3 16383 7 14 16384 (ofL [72061992352890881,16778240]) (ofL [1152921504606846975,274877906943]) s12_PM s12_QM s12_C16 s12_K16 := vx0 s12_B (pk0 s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_P : LLN := [[0,1,2,5,3,4,6]]
def s12_d_4 : LLN := [[w23,w5,w3,w9,w10],[w5,w3,w24,w9,w10],[w6,w4,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : m9 true s12_T 4 s12_d_4 := jx0 (nl := 0) (nx := []) (gx0 s12_P 0 []) s12_cfg (r5 true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := p8 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := rfl
def s12_d_5 : LLN := [[w2,w5,w3,w1,w9,w10],[w5,w3,w25,w1,w9,w10],[w6,w5,w3,w1,w9,w10],[w4,w5,w3,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : m9 true s12_T 5 s12_d_5 := jx0 (nl := 3) (nx := s12_x_4) (gx0 s12_P 6 [3343680]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := p8 s12_d_5
theorem s12_n_5 : 4 = s12_d_5.length := rfl
def s12_d_6 : LLN := [[w5,w3,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : m9 true s12_T 6 s12_d_6 := jx0 (nl := 4) (nx := s12_x_5) (gx0 s12_P 21 [4468100924138611540,613621442683361]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := r8 s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 17794509382209424384
def s13_R : LN := [0,1,2,3,4]
def s13_E : L3 := [(0,16,17),(1,8,10),(2,16,20),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : f5 s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List d4 := [(18374966859414961920,6,[0,2,4,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ s ∈ s13_Z, d5 true s13_R s13_T s := mk0 (jq0 (w := 8) s13_B s3_B s3_L (by decide +kernel)) zNil
def s13_C : List (Nat × L3) := [(0,[])]
def s13_t : Tabs := (s13_C.map (ck0 true s13_Z),[],[],[10,11,14,17,22,25,26,28,31],[2,3,6,8,9,12,16,18,19,24,27])
def s13_PM : LN := [1024,2048,16384,131072,4194304,33554432,67108864,268435456,2147483648]
def s13_QM : LN := [4,8,64,256,512,4096,65536,262144,524288,16777216,134217728]
def s13_C16 := p8 s13_t.cuts
def s13_K16 := p8 (s13_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : kx0 true s13_R s13_T s13_E s13_t 1 1 2047 9 11 2048 (ofL [36046397799139329,268566592]) (ofL [1152921504606846975,549755813887]) s13_PM s13_QM s13_C16 s13_K16 := vx0 s13_B (pk0 s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_P : LLN := [[0]]
def s13_d_6 : LLN := [[w5,w3,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : m9 true s13_T 6 s13_d_6 := jx0 (nl := 0) (nx := []) (gx0 s13_P 2 [126944]) s13_cfg (r5 true s13_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := r8 s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 17716591391177308672
def s14_R : LN := [0,1,2,3,4]
def s14_E : L3 := [(0,8,9),(1,17,19),(2,8,12),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : f5 s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List d4 := [(14757395258967641292,6,[0,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_Z_ok : ∀ s ∈ s14_Z, d5 true s14_R s14_T s := mk0 (jq0 (w := 2) s14_B s3_B s3_L (by decide +kernel)) zNil
def s14_C : List (Nat × L3) := [(0,[])]
def s14_t : Tabs := (s14_C.map (ck0 true s14_Z),[],[],[9,11,12,14,15,19,20,23,29],[1,4,7,8,10,17,21,25])
def s14_PM : LN := [512,2048,4096,16384,32768,524288,1048576,8388608,536870912]
def s14_QM : LN := [2,16,128,256,1024,131072,2097152,33554432]
def s14_C16 := p8 s14_t.cuts
def s14_K16 := p8 (s14_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : kx0 true s14_R s14_T s14_E s14_t 1 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s14_PM s14_QM s14_C16 s14_K16 := vx0 s14_B (pk0 s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_P : LLN := [[0]]
def s14_d_6 : LLN := [[w5,w3,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : m9 true s14_T 6 s14_d_6 := jx0 (nl := 0) (nx := []) (gx0 s14_P 2 [126944]) s14_cfg (r5 true s14_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := r8 s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 8391460049216894068
def s15_R : LN := [0,1,2]
def s15_E : L3 := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : f5 s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List d4 := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, d5 true s15_R s15_T s := zNil
def s15_C : List (Nat × L3) := []
def s15_t : Tabs := (s15_C.map (ck0 true s15_Z),[],[],[2,4,5,6],[0,7])
def s15_PM : LN := [4,16,32,64]
def s15_QM : LN := [1,128]
def s15_C16 := p8 s15_t.cuts
def s15_K16 := p8 (s15_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : kx0 true s15_R s15_T s15_E s15_t 0 0 3 4 2 4 85 255 s15_PM s15_QM s15_C16 s15_K16 := vx0 s15_B (pk0 s15_Z_ok (by decide)) (by decide +kernel)
def s15_P : LLN := []
def s15_d_2 : LLN := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : m9 true s15_T 2 s15_d_2 := jx0 (nl := 0) (nx := []) (gx0 s15_P 0 []) s15_cfg (r5 true s15_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 3 := r8 s15_B s15_l_2 (by decide +kernel)

def s16_T : Nat := 6674436491581611168
def s16_R : LN := [0,1,2,3]
def s16_E : L3 := [(0,4,5),(1,8,10),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : f5 s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List d4 := [(14757395258967641292,4,[0,2,3],false),(3689348814741910323,4,[0,3,2],false),(12297829382473034410,4,[3,1,2],false),(18374966859414961920,3,[0,2,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, d5 true s16_R s16_T s := mk0 (jq0 (w := 2) s16_B s1_B s1_L (by decide +kernel)) (mk0 (jq0 (w := 0) s16_B s10_B s10_L (by decide +kernel)) (mk0 (jq0 (w := 1) s16_B s5_B s5_L (by decide +kernel)) (mk0 (jq0 (w := 8) s16_B s15_B s15_L (by decide +kernel)) zNil)))
def s16_C : List (Nat × L3) := [(0,[(0,0,1)]),(1,[(0,0,2),(0,1,2)]),(1,[(0,0,2)]),(2,[]),(0,[]),(1,[]),(1,[(0,1,2)]),(3,[])]
def s16_t : Tabs := (s16_C.map (ck0 true s16_Z),[],[[]],[5,7,10,11,12],[0,1,2,3,4,6,8,9,13,15])
def s16_PM : LN := [32,128,1024,2048,4096]
def s16_QM : LN := [1,2,4,8,16,64,256,512,8192,32768]
def s16_C16 := p8 s16_t.cuts
def s16_K16 := p8 (s16_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : kx0 true s16_R s16_T s16_E s16_t 8 8 1023 5 10 1024 1100586419201 1125899906842623 s16_PM s16_QM s16_C16 s16_K16 := vx0 s16_B (pk0 s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_P : LLN := [[5,3,0,4,2,8,9,10,7,1,6]]
def s16_d_3 : LLN := [[w19,w3,w15,w9],[w18,w19,w3,w9],[w26,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : m9 true s16_T 3 s16_d_3 := jx0 (nl := 0) (nx := []) (gx0 s16_P 3 [658]) s16_cfg (r5 true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := p8 s16_d_3
theorem s16_n_3 : 3 = s16_d_3.length := rfl
def s16_d_4 : LLN := [[w19,w3,w1,w9],[w5,w3,w15,w1,w9],[w18,w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : m9 true s16_T 4 s16_d_4 := jx0 (nl := 3) (nx := s16_x_3) (gx0 s16_P 22 [240470074641748290,6489882]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := p8 s16_d_4
theorem s16_n_4 : 3 = s16_d_4.length := rfl
def s16_d_5 : LLN := [[w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : m9 true s16_T 5 s16_d_5 := jx0 (nl := 3) (nx := s16_x_4) (gx0 s16_P 16 [7160163757678989792,1928]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := r8 s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 18446564445292289184
def s17_R : LN := [0,1,2,3,4]
def s17_E : L3 := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : f5 s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List d4 := [(281470681808895,6,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_Z_ok : ∀ s ∈ s17_Z, d5 true s17_R s17_T s := mk0 (jq0 (w := 0) s17_B s16_B s16_L (by decide +kernel)) zNil
def s17_C : List (Nat × L3) := [(0,[])]
def s17_t : Tabs := (s17_C.map (ck0 true s17_Z),[],[],[5,10,11,12,14,17,18,20,24],[1,2,4,8,9,13,15])
def s17_PM : LN := [32,1024,2048,4096,16384,131072,262144,1048576,16777216]
def s17_QM : LN := [2,4,16,256,512,8192,32768]
def s17_C16 := p8 s17_t.cuts
def s17_K16 := p8 (s17_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : kx0 true s17_R s17_T s17_E s17_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := vx0 s17_B (pk0 s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_P : LLN := [[0]]
def s17_d_6 : LLN := [[w5,w3,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : m9 true s17_T 6 s17_d_6 := jx0 (nl := 0) (nx := []) (gx0 s17_P 2 [151520]) s17_cfg (r5 true s17_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := r8 s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 18407618454937206644
def s18_R : LN := [0,1,2,3]
def s18_E : L3 := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : f5 s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List d4 := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, d5 true s18_R s18_T s := zNil
def s18_C : List (Nat × L3) := []
def s18_t : Tabs := (s18_C.map (ck0 true s18_Z),[],[],[2,4,5,8,9,11],[0,1,3,7])
def s18_PM : LN := [4,16,32,256,512,2048]
def s18_QM : LN := [1,2,8,128]
def s18_C16 := p8 s18_t.cuts
def s18_K16 := p8 (s18_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : kx0 true s18_R s18_T s18_E s18_t 0 0 15 6 4 16 1118481 16777215 s18_PM s18_QM s18_C16 s18_K16 := vx0 s18_B (pk0 s18_Z_ok (by decide)) (by decide +kernel)
def s18_P : LLN := []
def s18_d_3 : LLN := [[w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : m9 true s18_T 3 s18_d_3 := jx0 (nl := 0) (nx := []) (gx0 s18_P 0 []) s18_cfg (r5 true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := r8 s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 17852541331059046336
def s19_R : LN := [0,1,2,3]
def s19_E : L3 := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : f5 s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List d4 := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, d5 true s19_R s19_T s := zNil
def s19_C : List (Nat × L3) := []
def s19_t : Tabs := (s19_C.map (ck0 true s19_Z),[],[],[6,9,10,13,15],[2,4,11])
def s19_PM : LN := [64,512,1024,8192,32768]
def s19_QM : LN := [4,16,2048]
def s19_C16 := p8 s19_t.cuts
def s19_K16 := p8 (s19_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : kx0 true s19_R s19_T s19_E s19_t 0 0 7 5 3 8 4681 32767 s19_PM s19_QM s19_C16 s19_K16 := vx0 s19_B (pk0 s19_Z_ok (by decide)) (by decide +kernel)
def s19_P : LLN := []
def s19_d_3 : LLN := [[w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : m9 true s19_T 3 s19_d_3 := jx0 (nl := 0) (nx := []) (gx0 s19_P 0 []) s19_cfg (r5 true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := r8 s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 3819110759015658752
def s20_R : LN := [0,1,2,3]
def s20_E : L3 := [(0,8,9),(1,12,14),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : f5 s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List d4 := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, d5 true s20_R s20_T s := zNil
def s20_C : List (Nat × L3) := []
def s20_t : Tabs := (s20_C.map (ck0 true s20_Z),[],[],[8,10,13],[0,5,9,11,14,15])
def s20_PM : LN := [256,1024,8192]
def s20_QM : LN := [1,32,512,2048,16384,32768]
def s20_C16 := p8 s20_t.cuts
def s20_K16 := p8 (s20_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : kx0 true s20_R s20_T s20_E s20_t 0 0 63 3 6 64 4161 262143 s20_PM s20_QM s20_C16 s20_K16 := vx0 s20_B (pk0 s20_Z_ok (by decide)) (by decide +kernel)
def s20_P : LLN := []
def s20_d_3 : LLN := [[w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : m9 true s20_T 3 s20_d_3 := jx0 (nl := 0) (nx := []) (gx0 s20_P 0 []) s20_cfg (r5 true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := r8 s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 15970007961638591904
def s21_R : LN := [0,1,2,3]
def s21_E : L3 := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : f5 s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List d4 := [(17361641481138401520,4,[1,0,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ s ∈ s21_Z, d5 true s21_R s21_T s := mk0 (jq0 (w := 4) s21_B s0_B s0_L (by decide +kernel)) zNil
def s21_C : List (Nat × L3) := [(0,[])]
def s21_t : Tabs := (s21_C.map (ck0 true s21_Z),[],[],[5,7,8,11,12,15],[1,3,4,6,9,13])
def s21_PM : LN := [32,128,256,2048,4096,32768]
def s21_QM : LN := [2,8,16,64,512,8192]
def s21_C16 := p8 s21_t.cuts
def s21_K16 := p8 (s21_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : kx0 true s21_R s21_T s21_E s21_t 1 1 63 6 6 64 1090785345 68719476735 s21_PM s21_QM s21_C16 s21_K16 := vx0 s21_B (pk0 s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_P : LLN := [[0]]
def s21_d_4 : LLN := [[w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : m9 true s21_T 4 s21_d_4 := jx0 (nl := 0) (nx := []) (gx0 s21_P 2 [1504]) s21_cfg (r5 true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := r8 s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 9173972424663793488
def s22_R : LN := [0,1,2,3]
def s22_E : L3 := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : f5 s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List d4 := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, d5 true s22_R s22_T s := zNil
def s22_C : List (Nat × L3) := []
def s22_t : Tabs := (s22_C.map (ck0 true s22_Z),[],[],[4,6,8,10,12,13],[0,5,15])
def s22_PM : LN := [16,64,256,1024,4096,8192]
def s22_QM : LN := [1,32,32768]
def s22_C16 := p8 s22_t.cuts
def s22_K16 := p8 (s22_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : kx0 true s22_R s22_T s22_E s22_t 0 0 7 6 3 8 37449 262143 s22_PM s22_QM s22_C16 s22_K16 := vx0 s22_B (pk0 s22_Z_ok (by decide)) (by decide +kernel)
def s22_P : LLN := []
def s22_d_3 : LLN := [[w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : m9 true s22_T 3 s22_d_3 := jx0 (nl := 0) (nx := []) (gx0 s22_P 0 []) s22_cfg (r5 true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := r8 s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 18410676042155940944
def s23_R : LN := [0,1,2,3,4]
def s23_E : L3 := [(0,4,5),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : f5 s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List d4 := [(17361641481138401520,4,[4,3,1,0],true),(71777214294589695,4,[0,1,2,4],false),(14757395258967641292,4,[0,2,4,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ s ∈ s23_Z, d5 true s23_R s23_T s := mk0 (jq0 (w := 4) s23_B s20_B s20_L (by decide +kernel)) (mk0 (jq0 (w := 0) s23_B s22_B s22_L (by decide +kernel)) (mk0 (jq0 (w := 2) s23_B s18_B s18_L (by decide +kernel)) zNil))
def s23_C : List (Nat × L3) := [(0,[]),(1,[]),(2,[])]
def s23_t : Tabs := (s23_C.map (ck0 true s23_Z),[],[],[4,10,11,12,16,19,21,22,25,31],[0,2,3,5,8,9,13,23])
def s23_PM : LN := [16,1024,2048,4096,65536,524288,2097152,4194304,33554432,2147483648]
def s23_QM : LN := [1,4,8,32,256,512,8192,8388608]
def s23_C16 := p8 s23_t.cuts
def s23_K16 := p8 (s23_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : kx0 true s23_R s23_T s23_E s23_t 3 3 255 10 8 256 (ofL [72340172838076673,4112]) (ofL [1152921504606846975,1048575]) s23_PM s23_QM s23_C16 s23_K16 := vx0 s23_B (pk0 s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_P : LLN := [[0,1,2]]
def s23_d_5 : LLN := [[w5,w3,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : m9 true s23_T 5 s23_d_5 := jx0 (nl := 0) (nx := []) (gx0 s23_P 4 [8448]) s23_cfg (r5 true s23_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := r8 s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 9187483429707480960
def s24_R : LN := [0,1,2,3]
def s24_E : L3 := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : f5 s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List d4 := [(12297829382473034410,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ s ∈ s24_Z, d5 true s24_R s24_T s := mk0 (jq0 (w := 1) s24_B s1_B s1_L (by decide +kernel)) zNil
def s24_C : List (Nat × L3) := [(0,[])]
def s24_t : Tabs := (s24_C.map (ck0 true s24_Z),[],[],[7,11,13,14],[3,5,6,15])
def s24_PM : LN := [128,2048,8192,16384]
def s24_QM : LN := [8,32,64,32768]
def s24_C16 := p8 s24_t.cuts
def s24_K16 := p8 (s24_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : kx0 true s24_R s24_T s24_E s24_t 1 1 15 4 4 16 4369 65535 s24_PM s24_QM s24_C16 s24_K16 := vx0 s24_B (pk0 s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_P : LLN := [[0]]
def s24_d_4 : LLN := [[w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : m9 true s24_T 4 s24_d_4 := jx0 (nl := 0) (nx := []) (gx0 s24_P 2 [3296]) s24_cfg (r5 true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := r8 s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 8649295062133929992
def s25_R : LN := [0,1,2,3]
def s25_E : L3 := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s25_B : f5 s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List d4 := [(18374966859414961920,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ s ∈ s25_Z, d5 true s25_R s25_T s := mk0 (jq0 (w := 8) s25_B s1_B s1_L (by decide +kernel)) zNil
def s25_C : List (Nat × L3) := [(0,[])]
def s25_t : Tabs := (s25_C.map (ck0 true s25_Z),[],[],[3,11,13,14],[1,2,5,6,7,9,10,15])
def s25_PM : LN := [8,2048,8192,16384]
def s25_QM : LN := [2,4,32,64,128,512,1024,32768]
def s25_C16 := p8 s25_t.cuts
def s25_K16 := p8 (s25_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : kx0 true s25_R s25_T s25_E s25_t 1 1 255 4 8 256 16843009 4294967295 s25_PM s25_QM s25_C16 s25_K16 := vx0 s25_B (pk0 s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_P : LLN := [[0]]
def s25_d_4 : LLN := [[w5,w3,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : m9 true s25_T 4 s25_d_4 := jx0 (nl := 0) (nx := []) (gx0 s25_P 2 [1248]) s25_cfg (r5 true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := r8 s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 9173973730333851776
def s26_R : LN := [0,1,2,3,4]
def s26_E : L3 := [(0,6,7),(1,5,7),(2,3,7),(3,16,24),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s26_B : f5 s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List d4 := [(14757395258967641292,6,[0,3,2,4],false),(17361641481138401520,6,[0,3,1,4],false),(9838263505978427528,4,[4,3,2],false),(18374966859414961920,5,[0,1,2,4],false),(12297829382473034410,5,[1,2,4,3],false),(12249977906276641280,4,[1,2,4],false),(71777214294589695,5,[0,1,4,2],false),(18446462603027742720,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_Z_ok : ∀ s ∈ s26_Z, d5 true s26_R s26_T s := mk0 (jq0 (w := 2) s26_B s16_B s16_L (by decide +kernel)) (mk0 (jq0 (w := 4) s26_B s6_B s6_L (by decide +kernel)) (mk0 (jq0 (w := 3) s26_B s5_B s5_L (by decide +kernel)) (mk0 (jq0 (w := 8) s26_B s24_B s24_L (by decide +kernel)) (mk0 (jq0 (w := 1) s26_B s25_B s25_L (by decide +kernel)) (mk0 (jq0 (w := 9) s26_B s1_B s1_L (by decide +kernel)) (mk0 (jq0 (w := 0) s26_B s11_B s11_L (by decide +kernel)) (mk0 (jq0 (w := 16) s26_B s22_B s22_L (by decide +kernel)) zNil)))))))
def s26_C : List (Nat × L3) := [(0,[]),(1,[(0,0,3),(0,0,2)]),(2,[]),(3,[(0,0,1)]),(4,[]),(5,[]),(0,[(0,1,3)]),(1,[(0,1,3),(0,0,2)]),(6,[(0,0,1)]),(1,[(0,0,2)]),(7,[]),(1,[(0,0,3)]),(1,[]),(6,[]),(3,[]),(1,[(2,0,3)]),(1,[(0,1,3)]),(1,[(3,1,3)]),(0,[(3,1,3)])]
def s26_t : Tabs := (s26_C.map (ck0 true s26_Z),[],[[]],[7,15,20,22,26,27,29,30],[3,4,5,6,10,14,16,18,19,21,23,31])
def s26_PM : LN := [128,32768,1048576,4194304,67108864,134217728,536870912,1073741824]
def s26_QM : LN := [8,16,32,64,1024,16384,65536,262144,524288,2097152,8388608,2147483648]
def s26_C16 := p8 s26_t.cuts
def s26_K16 := p8 (s26_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : kx0 true s26_R s26_T s26_E s26_t 19 19 4095 8 12 4096 (ofL [281543712968705,16781313]) (ofL [1152921504606846975,68719476735]) s26_PM s26_QM s26_C16 s26_K16 := vx0 s26_B (pk0 s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_P : LLN := [[4,5,0,13,14,12,9,2,6,10,17,3,7,16,8,19],[11,1,20,21,15,18,22,23]]
def s26_d_4 : LLN := [[w2,w27,w1,w28,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : m9 true s26_T 4 s26_d_4 := jx0 (nl := 0) (nx := []) (gx0 s26_P 0 []) s26_cfg (r5 true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := p8 s26_d_4
theorem s26_n_4 : 1 = s26_d_4.length := rfl
def s26_d_5 : LLN := [[w2,w27,w1,w9,w10],[w2,w5,w1,w28,w10],[w27,w5,w3,w1,w28,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : m9 true s26_T 5 s26_d_5 := jx0 (nl := 1) (nx := s26_x_4) (gx0 s26_P 28 [49740491779435298,12948888027762529456,82511608355604]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := p8 s26_d_5
theorem s26_n_5 : 3 = s26_d_5.length := rfl
def s26_d_6 : LLN := [[w2,w5,w1,w9,w10],[w27,w5,w3,w1,w9,w10],[w29,w5,w3,w1,w9,w10],[w5,w3,w1,w28,w10],[w30,w5,w3,w1,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : m9 true s26_T 6 s26_d_6 := jx0 (nl := 3) (nx := s26_x_5) (gx0 s26_P 146 [16661923389253771810,7052719480024991233,8111276752094575454,919422396380962,13212163827521553591,4699987081909700888,12682295546573175108,1347334436608809337,3134946842319696155,3110613167325983208,3692076702687243035,12365102537481757921,43418]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := p8 s26_d_6
theorem s26_n_6 : 5 = s26_d_6.length := rfl
def s26_d_7 : LLN := [[w5,w3,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : m9 true s26_T 7 s26_d_7 := jx0 (nl := 5) (nx := s26_x_6) (gx0 s26_P 26 [554857770728170674,3799689970934161547,3252]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := r8 s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 17793431860813953024
def s27_R : LN := [0,1,2,3,4]
def s27_E : L3 := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : f5 s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List d4 := [(12249977906276641280,4,[1,4,2],false),(14699973487531969536,4,[0,4,2],false),(723401728380766730,4,[1,3,4],false),(18374686483949813760,4,[0,1,2],false),(12297829382473034410,6,[1,2,3,4],false),(868082074056920076,4,[0,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(9838263505978427528,4,[2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_Z_ok : ∀ s ∈ s27_Z, d5 true s27_R s27_T s := mk0 (jq0 (w := 9) s27_B s2_B s2_L (by decide +kernel)) (mk0 (jq0 (w := 10) s27_B s2_B s2_L (by decide +kernel)) (mk0 (jq0 (w := 1) s27_B s1_B s1_L (by decide +kernel)) (mk0 (jq0 (w := 24) s27_B s2_B s2_L (by decide +kernel)) (mk0 (jq0 (w := 1) s27_B s3_B s3_L (by decide +kernel)) (mk0 (jq0 (w := 2) s27_B s1_B s1_L (by decide +kernel)) (mk0 (jq0 (w := 2) s27_B s3_B s3_L (by decide +kernel)) (mk0 (jq0 (w := 3) s27_B s0_B s0_L (by decide +kernel)) zNil)))))))
def s27_C : List (Nat × L3) := [(0,[]),(1,[(2,0,2)]),(2,[]),(3,[]),(1,[]),(4,[(3,1,2)]),(5,[(0,0,1)]),(5,[]),(4,[]),(6,[]),(7,[]),(6,[(3,1,2)]),(0,[(2,0,2)]),(5,[(2,0,1)]),(7,[(3,0,1)]),(7,[(0,0,1)]),(7,[(3,0,2)]),(1,[(2,1,2)]),(3,[(2,0,2)]),(2,[(0,0,1)]),(0,[(2,1,2)])]
def s27_t : Tabs := (s27_C.map (ck0 true s27_Z),[],[[],[0]],[11,13,14,15,17,18,19,21,22,23,25,26,28,29,30,31],[1,2,3,5,6,7,8,9,10,16,20,24,27])
def s27_PM : LN := [2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s27_QM : LN := [2,4,8,32,64,128,256,512,1024,65536,1048576,16777216,134217728]
def s27_C16 := p8 s27_t.cuts
def s27_K16 := p8 (s27_t.kws.map qv0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : kx0 true s27_R s27_T s27_E s27_t 21 21 8191 16 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,32772]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,268435455]) s27_PM s27_QM s27_C16 s27_K16 := vx0 s27_B (pk0 s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_P : LLN := [[3,2,0,8,4,5,9,7,11,10,6,14,1,21,23,35],[26,28,30,24,39,25,29,31,61,22,27,48,12,13,43,47],[46,34,36,38,40,41,18,44,45,63,64,68,70,72,82,86],[95,115,137,139,156,32,49,59,66,73,71,79,85,87,90,91],[94,37,102,105,83,114,118,122,125,142,146,81,171,176,178,42],[51,52,57,69,222,78,80,88,89,92,98,99,101,106,111,112],[116,119,77,124,126,127,136,140,143,144,145,161,33,15,16,50],[53,55,17,196,197,58,198,206,213,19,74,75,229,93,96,103],[250,84,107,108,104,109,110,216,113,120,76,123,129,138,207,141],[214,149,155,157,162,165,100,183,186,187,192,195,200,202,203,199],[201,208,211,217,223,227,230,20,239,243,221,246,219,240,241,231],[244,236,255,263,245,252,256,267,268,128,276,131,278,279,280,281],[284,260,287,289,293,294,296,297,298,299,154,261,300,264,303,304],[305,306,237,308,238,163,310,166,312,225,147,158,54,164,62,170],[148,67,174,179,181,189,190,175,97,150,177,212,215,151,153,117],[121,226,152]]
def s27_d_3 : LLN := [[w31,w27,w32,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : m9 true s27_T 3 s27_d_3 := jx0 (nl := 0) (nx := []) (gx0 s27_P 1 [2]) s27_cfg (r5 true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := p8 s27_d_3
theorem s27_n_3 : 1 = s27_d_3.length := rfl
def s27_d_4 : LLN := [[w18,w5,w3,w33,w10],[w34,w27,w32,w1,w9],[w31,w27,w32,w1,w9],[w31,w27,w3,w15,w10],[w18,w35,w5,w3,w10],[w2,w27,w32,w15,w9],[w18,w2,w27,w32,w9],[w18,w5,w3,w36,w10],[w37,w27,w32,w3,w15],[w38,w37,w3,w15,w10],[w18,w5,w3,w39,w10],[w40,w3,w1,w9,w10],[w18,w40,w3,w9,w10],[w18,w41,w5,w3,w42],[w18,w5,w3,w42,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : m9 true s27_T 4 s27_d_4 := jx0 (nl := 1) (nx := s27_x_3) (gx0 s27_P 13 [13052191156960493851,34]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := p8 s27_d_4
theorem s27_n_4 : 15 = s27_d_4.length := rfl
def s27_d_5_0 : LLN := [[w44,w5,w3,w1,w9,w10],[w5,w3,w1,w33,w9,w10],[w45,w5,w3,w1,w9,w10],[w5,w3,w1,w46,w9,w10],[w34,w27,w3,w1,w9,w10],[w34,w18,w5,w3,w9,w10],[w5,w3,w1,w47,w9,w10],[w48,w5,w3,w1,w9,w10],[w49,w5,w3,w1,w9,w10],[w31,w27,w3,w1,w9,w10],[w31,w5,w3,w15,w10],[w38,w50,w3,w1,w9,w10],[w5,w3,w1,w51,w9,w10],[w35,w5,w3,w1,w9,w10],[w50,w5,w3,w15,w9,w10],[w18,w50,w5,w3,w9,w10],[w38,w2,w32,w1,w9,w10],[w2,w27,w32,w1,w9,w10],[w2,w27,w32,w1,w9],[w2,w27,w3,w15,w9,w10],[w18,w2,w27,w3,w9,w10],[w52,w5,w3,w1,w9,w10],[w44,w18,w5,w3,w9,w10],[w18,w52,w5,w3,w9,w10],[w53,w5,w3,w1,w9,w10],[w2,w54,w3,w1,w9,w10],[w55,w5,w3,w1,w9,w10],[w56,w5,w3,w1,w9,w10],[w2,w57,w3,w1,w9,w10],[w18,w58,w3,w9,w10],[w58,w3,w1,w28,w9,w10],[w59,w58,w3,w1,w9,w10],[w60,w5,w3,w1,w9,w10],[w61,w5,w3,w1,w9,w10],[w59,w62,w5,w3,w1,w10],[w63,w5,w3,w1,w9,w10],[w18,w64,w5,w3,w9,w10],[w65,w5,w3,w1,w9,w10],[w66,w26,w3,w1,w9,w10],[w67,w5,w3,w1,w9,w10],[w68,w5,w3,w1,w9,w10],[w5,w3,w1,w69,w9,w10],[w66,w27,w3,w1,w9,w10],[w70,w71,w3,w1,w9,w10],[w72,w5,w3,w1,w9,w10],[w70,w5,w3,w73,w9,w10],[w5,w3,w1,w36,w9,w10],[w70,w18,w5,w3,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : m9 true s27_T 5 s27_d_5_0 := jx0 (nl := 15) (nx := s27_x_4) (gx0 s27_P 111 [1346835155574176283,3072055591468007594,12270543454720893986,6919270887659866803,12926284841694605315,13961080254271000501,7044107837305990145,2022594593531454982,16888958217682988]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : LLN := [[w7,w27,w3,w73,w9,w10],[w7,w27,w32,w3,w1,w9],[w29,w13,w5,w32,w1,w9],[w7,w18,w27,w3,w9,w10],[w74,w5,w3,w1,w9,w10],[w7,w38,w3,w1,w9,w10],[w7,w5,w3,w75,w9,w10],[w76,w5,w3,w1,w9,w10],[w7,w77,w3,w1,w9,w10],[w7,w18,w26,w3,w9,w10],[w78,w5,w3,w1,w9,w10],[w7,w57,w3,w1,w9,w10],[w79,w5,w3,w1,w9,w10],[w5,w3,w1,w80,w9,w10],[w81,w5,w82,w3,w1,w10],[w81,w5,w83,w32,w1,w10],[w37,w27,w32,w3,w1,w9],[w37,w27,w3,w15,w10],[w84,w5,w3,w1,w9,w10],[w38,w37,w3,w1,w9,w10],[w81,w37,w5,w3,w1,w10],[w37,w5,w32,w3,w15,w10],[w85,w5,w3,w1,w9,w10],[w37,w5,w3,w42,w1,w10],[w86,w3,w15,w10],[w38,w27,w3,w1,w9,w10],[w38,w27,w32,w3,w1,w9],[w5,w3,w1,w87,w9,w10],[w5,w88,w3,w1,w9,w10],[w38,w5,w3,w15,w9,w10],[w18,w38,w5,w3,w9,w10],[w89,w5,w3,w1,w9,w10],[w18,w5,w3,w73,w9,w10],[w90,w5,w3,w73,w9,w10],[w5,w3,w1,w39,w9,w10],[w91,w5,w3,w1,w9,w10],[w71,w27,w3,w1,w9,w10],[w18,w81,w5,w32,w3,w10],[w92,w5,w3,w1,w9,w10],[w5,w3,w1,w93,w9,w10],[w18,w81,w5,w3,w1,w10],[w18,w81,w5,w3,w10],[w27,w5,w32,w3,w15,w9],[w18,w27,w5,w32,w3,w9],[w5,w94,w3,w1,w9,w10],[w95,w5,w3,w1,w9,w10],[w68,w18,w5,w3,w9,w10],[w18,w5,w94,w3,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : m9 true s27_T 5 s27_d_5_1 := jx0 (nl := 15) (nx := s27_x_4) (gx0 s27_P 94 [2524005152283755499,4908943559795389243,12932931857574593041,190807062210706217,7471536026006184990,2441338235692203184,1174419223427726171,65596]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : LLN := [[w91,w18,w5,w3,w9,w10],[w18,w95,w5,w3,w9,w10],[w66,w18,w27,w3,w9,w10],[w5,w3,w1,w96,w9,w10],[w97,w5,w3,w1,w9,w10],[w98,w18,w3,w9,w10],[w99,w41,w5,w3,w1,w9],[w41,w5,w3,w42,w1,w9],[w18,w41,w5,w3,w9],[w99,w18,w5,w3,w15,w10],[w18,w5,w3,w15,w43,w10],[w99,w41,w5,w3,w15,w9],[w41,w5,w3,w15,w42,w9],[w18,w100,w3,w1,w9,w10],[w26,w5,w101,w1,w9,w10],[w100,w102,w3,w1,w9,w10],[w100,w5,w3,w1,w9,w10],[w100,w3,w1,w9,w10],[w103,w5,w3,w1,w9,w10],[w18,w5,w3,w42,w1,w10],[w99,w5,w3,w1,w43,w9],[w104,w5,w3,w1,w9,w10],[w99,w5,w3,w42,w1,w10],[w18,w90,w5,w3,w43,w9],[w105,w5,w3,w1,w9,w10],[w90,w5,w3,w1,w43,w9],[w18,w71,w5,w3,w9,w10],[w18,w90,w5,w3,w42,w10],[w18,w5,w3,w42,w10],[w66,w18,w26,w3,w9,w10],[w18,w67,w5,w3,w9,w10],[w18,w5,w3,w69,w9,w10],[w18,w26,w5,w101,w9,w10],[w18,w100,w102,w3,w9,w10],[w18,w100,w5,w3,w9,w10],[w18,w100,w3,w9,w10],[w18,w103,w5,w3,w9,w10],[w18,w104,w5,w3,w9,w10],[w99,w18,w5,w3,w42,w10],[w99,w18,w5,w3,w43,w9],[w105,w18,w5,w3,w9,w10],[w106,w5,w3,w1,w9,w10],[w107,w5,w3,w1,w9,w10],[w108,w5,w3,w1,w9,w10],[w30,w90,w5,w3,w42,w1],[w109,w5,w3,w1,w9,w10],[w90,w5,w3,w1,w110,w9],[w111,w5,w3,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : m9 true s27_T 5 s27_d_5_2 := jx0 (nl := 15) (nx := s27_x_4) (gx0 s27_P 80 [2451683335345326172,7782237777273299218,12910766532080354016,5994345743431477921,1950435497520157515,1993504861826325548,78990170]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_3 : LLN := [[w5,w3,w1,w112,w9,w10],[w113,w5,w3,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_3 : m9 true s27_T 5 s27_d_5_3 := jx0 (nl := 15) (nx := s27_x_4) (gx0 s27_P 1 [3]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5 : LLN := ((s27_d_5_0 ++ s27_d_5_1) ++ (s27_d_5_2 ++ s27_d_5_3))
theorem s27_l_5 : m9 true s27_T 5 s27_d_5 := (r6 (r6 s27_l_5_0 s27_l_5_1) (r6 s27_l_5_2 s27_l_5_3))
def s27_x_5 := p8 s27_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 146 = s27_d_5.length := by decide +kernel
def s27_d_6_0 : LLN := [[w34,w5,w3,w1,w9,w10],[w31,w5,w3,w1,w9,w10],[w50,w5,w3,w1,w9,w10],[w2,w27,w3,w1,w9,w10],[w2,w5,w3,w15,w9,w10],[w18,w2,w5,w3,w1,w9,w10],[w18,w2,w5,w3,w9,w10],[w2,w5,w3,w1,w9,w10,w114],[w90,w2,w5,w3,w1,w9,w10],[w2,w5,w3,w1,w28,w9,w10],[w59,w2,w5,w3,w1,w9,w10],[w58,w3,w1,w9,w10],[w62,w5,w3,w1,w9,w10],[w64,w5,w3,w1,w9,w10],[w18,w19,w5,w3,w9,w10],[w19,w5,w3,w1,w28,w9,w10],[w59,w19,w5,w3,w1,w9,w10],[w66,w5,w3,w1,w9,w10],[w70,w5,w3,w1,w9,w10],[w115,w7,w3,w1,w9,w10],[w7,w27,w3,w1,w9,w10],[w7,w5,w83,w3,w1,w9,w10],[w7,w5,w32,w3,w1,w9,w10],[w29,w13,w5,w3,w1,w9,w10],[w7,w18,w5,w3,w9,w10],[w7,w5,w3,w1,w28,w9,w10],[w59,w7,w5,w3,w1,w9,w10],[w116,w5,w3,w1,w9,w10],[w37,w27,w3,w1,w9,w10],[w37,w5,w32,w3,w1,w9,w10],[w37,w5,w3,w15,w10],[w90,w37,w5,w3,w1,w9,w10],[w86,w3,w1,w9,w10],[w5,w3,w1,w117,w9,w10],[w5,w3,w117,w9,w10],[w5,w3,w118,w9,w10],[w115,w5,w3,w15,w10],[w50,w27,w5,w3,w1,w9,w10],[w38,w5,w32,w3,w1,w9,w10],[w38,w5,w3,w1,w9,w10],[w27,w5,w3,w1,w73,w9,w10],[w5,w3,w1,w73,w9,w10],[w70,w27,w5,w3,w1,w9,w10],[w116,w27,w5,w3,w1,w9,w10],[w81,w5,w32,w3,w1,w9,w10],[w81,w5,w3,w1,w9,w10],[w27,w5,w32,w3,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : m9 true s27_T 6 s27_d_6_0 := jx0 (nl := 146) (nx := s27_x_5) (gx0 s27_P 812 [269846553295524119,1662375454605121712,12829368578014848091,2446152942737928198,17407291734528668324,12731877082438646547,10933254675706701764,10609459715631677451,16222569131522235276,21145816428323825,4799748764181078591,12732433800631808577,809545215922749936,8944151425531890699,10259018280565279488,4282746455129260252,12684020096760023819,2337205285812219936,16232084531739373537,9309804328608551409,378092797246736486,7202526925806900976,378126474594947889,17372388273160267504,9301360479058739059,7998416028629430664,738313738701586243,7362080087628005185,13071398910102219839,2289272412795196753,4539869345604396603,16318549300232392989,1302123184799232786,1291463382880223522,15218262478322888960,16426338967580935921,17432611409886438384,8075041119982794257,3473742050861945328,15069325987483596053,2699100531132272640,1081158317961491757,15107032920961523504,2484682982129868211,13182036401939559404,17468055910415929139,76363415624479264,1577046157835697439,5558025653122629666,4612547215494291968,2234927957461238017,136337268089319182,3833378768371518062,360289074002813668,5612925518271938846,6784074903220314142,2873396481474053600,6782948894821008608,17732607153103036449,11155528440906058576,3814833866650539535,10823115752524018157,17436056465973395353,3463553445068083247,15087480279108350256,5692625756896702237,2306367579592261685,3415118922846835952,5697165710203232498,15129280412946371832,4107481805814235200,135262268125869622]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : LLN := [[w27,w5,w32,w3,w1,w9],[w29,w5,w32,w3,w1,w9],[w27,w5,w3,w15,w9,w10],[w18,w27,w5,w3,w1,w9,w10],[w18,w27,w5,w3,w9,w10],[w90,w27,w5,w3,w1,w9,w10],[w77,w5,w3,w1,w9,w10],[w5,w3,w1,w119,w9,w10],[w98,w3,w1,w9,w10],[w18,w5,w3,w1,w9,w10],[w5,w3,w1,w9,w120],[w41,w5,w3,w1,w9,w10],[w41,w5,w3,w1,w9],[w18,w5,w3,w15,w9,w10],[w18,w5,w3,w15,w10],[w90,w5,w3,w15,w9,w10],[w5,w15,w121,w9,w10],[w98,w3,w15,w9,w10],[w18,w5,w3,w9,w10],[w5,w3,w15,w9,w120],[w41,w5,w3,w15,w9,w10],[w41,w5,w3,w15,w9],[w5,w3,w15,w9,w10],[w66,w18,w5,w3,w1,w9,w10],[w18,w26,w5,w3,w1,w9,w10],[w26,w5,w3,w1,w9,w10],[w99,w18,w5,w3,w1,w9,w10],[w99,w5,w3,w1,w9,w10],[w18,w5,w3,w1,w43,w9,w10],[w5,w3,w1,w43,w9,w10],[w18,w5,w3,w122,w9,w10],[w18,w90,w5,w3,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : m9 true s27_T 6 s27_d_6_1 := jx0 (nl := 146) (nx := s27_x_5) (gx0 s27_P 684 [15650993208578761472,653287862856030517,301515746293075856,15636666352169650953,16149368950147989007,2513093263362736161,15785205768049295121,1364941199631514959,5978195548052586765,8957661128518858879,6592999920843194248,3532000029840530117,10608510496292270867,10621231609867658481,13846224520556441,4098391244592321343,7931439144576868611,16267266982681670183,605317655405800385,16145424352762060816,1184411646842396180,1153204689104695603,16221404204932034567,17293927095990230641,1256512190455144834,2440984266361860352,5206724281344533797,85009842235240776,4933430754821410063,4763171235409449079,1230628389691396626,8152097036180914292,509189405416490820,16434448945435979265,13710049635955121681,2844552176093766113,14032158829212417650,11408427165918815531,16239418439697827304,2455271106218428163,72357766047941745,7926618399814652176,6845726451583316449,1688858063131418129,16455592296438747377,16146214254419379217,17876419906737869361,2259911606568769015,4103499547863812340,45305596258309459,23100830116041871,2734597264318991151,563104986053370719,1135734638700952926,16170050657749065530,332086097535225,17573065402043421009,4751032544]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_2 : LLN := [[w18,w90,w5,w3,w9,w10],[w66,w18,w5,w3,w9,w10],[w18,w26,w5,w3,w9,w10],[w99,w18,w5,w3,w9,w10],[w18,w5,w3,w43,w9,w10],[w123,w5,w3,w1,w9,w10],[w90,w5,w3,w1,w9,w10],[w54,w5,w3,w1,w9,w10],[w124,w3,w1,w9,w10],[w70,w90,w5,w3,w1,w9,w10],[w90,w71,w5,w3,w1,w9,w10],[w71,w5,w3,w1,w9,w10],[w99,w90,w5,w3,w1,w9,w10],[w90,w5,w3,w42,w1,w9,w10],[w5,w3,w42,w1,w9,w10],[w90,w5,w3,w1,w9,w125],[w30,w90,w5,w3,w1,w9],[w126,w3,w1,w9,w10],[w5,w3,w127,w9,w10],[w128,w5,w3,w1,w9,w10],[w128,w5,w3,w9,w10],[w57,w5,w3,w1,w9,w10],[w5,w3,w1,w129,w9,w10],[w5,w3,w1,w130,w9,w10],[w5,w3,w130,w9,w10],[w5,w3,w131,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_2 : m9 true s27_T 6 s27_d_6_2 := jx0 (nl := 146) (nx := s27_x_5) (gx0 s27_P 410 [3410647423735829728,1022068662553040381,9495260325780397871,6172447201380374776,6210223210422726901,14263165145350868821,15635530030929962492,23337065765623122,17410784260961293677,15123249110849876085,12749691219566599689,2164043358970152437,2163810782348837021,4467853886209658965,1152943359386915633,16154714546742609120,6779008228106895409,1661599907143620064,11485951598937259969,3681304568860442677,16208469554714702097,18315877865675066624,11461132432975335171,16180692431634210663,1094105530966770418,1237928052689379198,6782421055796417248,16167395239741244896,2440971752841420357,2172107554575237683,16163452330952229348,13400004120377564709,3459612443713447409,1097927497994937021,3327562465422450480,2163326537991865123,6775012537598346722,12539166935033714146,503393797]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6 : LLN := (s27_d_6_0 ++ (s27_d_6_1 ++ s27_d_6_2))
theorem s27_l_6 : m9 true s27_T 6 s27_d_6 := (r6 s27_l_6_0 (r6 s27_l_6_1 s27_l_6_2))
def s27_x_6 := p8 s27_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 105 = s27_d_6.length := by decide +kernel
def s27_d_7_0 : LLN := [[w2,w5,w3,w1,w9,w10],[w19,w5,w3,w1,w9,w10],[w7,w5,w3,w1,w9,w10],[w37,w5,w3,w1,w9,w10],[w115,w5,w3,w1,w9,w10],[w27,w5,w3,w1,w9,w10],[w29,w5,w3,w1,w9,w10],[w5,w3,w15,w1,w9,w10],[w5,w3,w15,w9,w10],[w5,w3,w1,w9,w16,w10],[w17,w5,w3,w1,w9,w10],[w18,w5,w3,w1,w9,w10],[w18,w5,w3,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_0 : m9 true s27_T 7 s27_d_7_0 := jx0 (nl := 105) (nx := s27_x_6) (gx0 s27_P 719 [10453621716177511267,10379455294706156267,2177693706589802672,6566999300022597350,1381675430185447931,3690654889301909011,72357923669541393,2482012801768241361,2864818550527300327,1252389009017218575,1851279622156325683,14331319566673711120,2468520019952845625,2144032356000822215,7127829331652533278,3689055859030237794,496312827726659778,166526813264925491,23065633310916384,217050218682651170,17428942601018435102,230532340051754778,2181680672501261150,4553203958930216672,12761617132238050234,16144555916776979197,14259393806974536433,6555291831074804538,12610093709732640241,17077670539465707927,10011607937080898016,16011950409510088704,585237061843365424,1238826421705572606,1306625679905977585,8169921223740956928,8377945743979485937,8282418782971315968,17298063388167901201,1242151207091310769,1315802186634957280,17295264175159880434,12643380145017705073,57126870110032971,2234364863394415092,3468581357928632828,6936352796662837248,15020335850948943872,432347776186383876,424057458715001862,7926808151383629314,17460422715530331151,810529144978616195,3815077050754076928,15858674783523028399,10101315604684231253,586022140995612536,2238306608012718360,1365119234093293071,140561054386556757,6897631166869999421,17872611009757205080,503843066]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_1 : LLN := [[w5,w3,w122,w1,w9,w10],[w5,w3,w1,w9,w10,w114],[w132,w5,w3,w1,w9,w10],[w90,w5,w3,w1,w9,w10],[w5,w3,w1,w28,w9,w10],[w5,w3,w1,w9,w10,w125],[w59,w5,w3,w1,w9,w10],[w30,w5,w3,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_1 : m9 true s27_T 7 s27_d_7_1 := jx0 (nl := 105) (nx := s27_x_6) (gx0 s27_P 355 [76564359879406817,8072453937310342672,9291240496154308615,76313872286494481,16153874299665518848,16147499439935747318,16146777266957847542,1153769435570381555,15273677075280431183,135492843149852928,1376336010375397886,8538313989739754739,420012342505315318,1665119176517046046,8579639783293591342,1087338049630668273,72058811107700745,8945318418995768576,6774258277392852418,27087500862243935,431789017535012960,849643356161506,6958607086462583555,1081152914092744704,278675959512509963,486113907619249923,4813008800792186624,17645373683075801330,566261557625979,16177757102784382470,16455596557720162065,85784170462721]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7 : LLN := (s27_d_7_0 ++ s27_d_7_1)
theorem s27_l_7 : m9 true s27_T 7 s27_d_7 := (r6 s27_l_7_0 s27_l_7_1)
def s27_x_7 := p8 s27_d_7
theorem s27_n_7 : 21 = s27_d_7.length := rfl
def s27_d_8 : LLN := [[w5,w3,w1,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : m9 true s27_T 8 s27_d_8 := jx0 (nl := 21) (nx := s27_x_7) (gx0 s27_P 42 [12337808246217859883,7910234524384703923,13239376422593939036,14271762407538031324,180996536]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := r8 s27_B s27_l_8 (by decide +kernel)

def stop_T : Nat := 17216815707330464256
def stop_R : LN := [0,1,2,3,4,5]
def stop_E : L3 := [(0,8,9),(1,12,14),(2,9,13),(3,1,9),(4,2,18),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : f5 stop_T stop_R stop_E = true := by decide +kernel
def stop_Z : List d4 := [(18446744069414584320,7,[2,3,4,1,0],false),(280375465148160,6,[2,5,1,0],false),(3435973836,5,[0,2,3,4],false),(13889313184910721216,5,[0,5,3,4],false),(14699973487531969536,4,[0,2,4],false),(4294967295,7,[2,0,3,4,1],false),(17361641481138401520,7,[3,0,4,5,1],false),(18374966859414961920,7,[2,5,4,1,0],false),(14757395258967641292,7,[2,5,3,0,4],false),(9838263505978427528,4,[2,3,5,4],false),(11574427654092267680,4,[3,1,4,5],false),(12249977906276641280,4,[5,4,1,2],true),(17294086455919964160,5,[0,4,5,1],false),(12297829382473034410,6,[2,1,3,4,5],false),(281470681808895,8,[2,1,3,5,0],false),(225176545447116,6,[2,5,3,0],false),(17361641477096079360,6,[3,4,1,0],false),(18374966855136706560,6,[2,4,1,0],false),(17361641477348724495,9,[2,3,4,1,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, d5 true stop_R stop_T s := mk0 (jq0 (w := 32) stop_B s4_B s4_L (by decide +kernel)) (mk0 (jq0 (w := 8) stop_B s6_B s6_L (by decide +kernel)) (mk0 (jq0 (w := 2) stop_B s7_B s7_L (by decide +kernel)) (mk0 (jq0 (w := 6) stop_B s8_B s8_L (by decide +kernel)) (mk0 (jq0 (w := 10) stop_B s2_B s2_L (by decide +kernel)) (mk0 (jq0 (w := 0) stop_B s12_B s12_L (by decide +kernel)) (mk0 (jq0 (w := 4) stop_B s13_B s13_L (by decide +kernel)) (mk0 (jq0 (w := 8) stop_B s14_B s14_L (by decide +kernel)) (mk0 (jq0 (w := 2) stop_B s17_B s17_L (by decide +kernel)) (mk0 (jq0 (w := 3) stop_B s18_B s18_L (by decide +kernel)) (mk0 (jq0 (w := 5) stop_B s19_B s19_L (by decide +kernel)) (mk0 (jq0 (w := 9) stop_B s20_B s20_L (by decide +kernel)) (mk0 (jq0 (w := 12) stop_B s21_B s21_L (by decide +kernel)) (mk0 (jq0 (w := 1) stop_B s23_B s23_L (by decide +kernel)) (mk0 (jq0 (w := 0) stop_B s26_B s26_L (by decide +kernel)) (mk0 (jq0 (w := 2) stop_B s16_B s16_L (by decide +kernel)) (mk0 (jq0 (w := 36) stop_B s3_B s3_L (by decide +kernel)) (mk0 (jq0 (w := 40) stop_B s3_B s3_L (by decide +kernel)) (mk0 (vz0 (src := 2) (dst := 5) stop_B s27_B s27_L (by decide +kernel)) zNil))))))))))))))))))
set_option maxRecDepth 16384 in
def stop_C : List (Nat × L3) := [(0,[(0,0,1),(0,1,4)]),(0,[(0,0,1),(0,5,3)]),(1,[(0,0,3),(0,0,2)]),(0,[(3,2,3),(0,0,1)]),(2,[(0,1,2),(0,0,2)]),(1,[(0,1,3),(0,0,2)]),(1,[(2,0,2),(0,1,3)]),(1,[(0,1,3)]),(3,[(2,1,2)]),(4,[]),(1,[(1,2,3),(0,4,0)]),(0,[]),(5,[]),(6,[]),(7,[]),(8,[]),(8,[(0,1,3)]),(9,[]),(5,[(0,1,2),(0,0,2)]),(10,[]),(11,[]),(8,[(0,0,2),(0,2,3)]),(0,[(0,0,3)]),(0,[(0,1,3)]),(5,[(0,0,1),(3,5,2)]),(1,[(0,0,3)]),(0,[(3,2,3)]),(5,[(3,3,4),(0,1,2)]),(12,[(0,0,2)]),(12,[]),(13,[]),(1,[(2,0,3)]),(5,[(3,3,4),(0,0,2)]),(0,[(0,1,4)]),(5,[(0,1,2)]),(7,[(3,3,4)]),(13,[(2,1,3)]),(6,[(0,1,3)]),(6,[(0,1,3),(0,0,1)]),(7,[(0,1,4)]),(8,[(0,1,3),(0,2,3)]),(5,[(0,1,2),(0,2,4)]),(14,[(0,3,4),(0,2,4)]),(15,[(0,2,3),(0,1,3)]),(3,[(0,0,1)]),(1,[(0,0,2)]),(1,[(1,2,3)]),(1,[(3,2,3)]),(1,[(2,0,2)]),(6,[(3,2,4),(0,1,3)]),(16,[(3,1,2)]),(12,[(3,1,3)]),(17,[(3,1,2)]),(5,[(3,3,4),(3,1,2)]),(15,[(3,0,2),(0,1,3)]),(0,[(3,0,1),(0,1,3)]),(5,[(3,0,2),(0,2,4)]),(8,[(0,0,2),(0,1,3)]),(0,[(3,2,3),(3,0,1)]),(5,[(3,3,4),(3,0,2)]),(1,[(2,0,2),(0,0,2)]),(1,[(0,2,3)]),(17,[(0,2,3)]),(1,[(2,2,3)]),(15,[(0,0,2)]),(17,[(0,0,3)]),(17,[(2,0,3),(1,4,1)]),(14,[]),(15,[(0,0,3)]),(16,[(0,2,3)]),(15,[(2,0,3)]),(8,[(3,2,3)]),(0,[(0,3,4)]),(5,[(0,1,4)]),(15,[(0,2,3)]),(15,[(2,2,3)]),(14,[(0,3,4)]),(15,[(0,1,3)]),(14,[(3,3,4)]),(15,[(3,1,3)]),(15,[(3,0,2)]),(0,[(0,0,1)]),(5,[(0,0,2)]),(0,[(2,3,4),(0,0,1)]),(0,[(3,0,1)]),(5,[(3,0,2)]),(18,[(0,1,4),(0,0,4)]),(18,[(0,0,4),(0,0,3)]),(16,[]),(3,[]),(14,[(0,0,4),(0,0,1)]),(5,[(0,0,1)]),(18,[(3,2,3),(0,0,4)]),(18,[(0,0,4),(0,0,1)]),(5,[(0,2,4)]),(5,[(2,0,1)]),(5,[(3,3,4)]),(17,[]),(14,[(0,2,4),(0,1,2)]),(14,[(0,0,2),(0,2,4)]),(5,[(3,1,2)]),(5,[(0,0,4)]),(14,[(0,3,4),(0,0,1)]),(8,[(3,1,3)]),(17,[(0,0,2)]),(17,[(3,2,3)]),(17,[(2,0,2)]),(14,[(3,0,2),(0,1,2)]),(17,[(2,0,3)]),(15,[]),(5,[(3,1,4)]),(0,[(2,3,4)]),(14,[(0,0,4)]),(18,[(0,0,4)]),(14,[(2,0,4)]),(14,[(0,2,4)]),(14,[(2,2,4)]),(14,[(0,0,1)]),(14,[(0,1,2)]),(14,[(0,0,2)]),(14,[(3,0,2)])]
def stop_t : Tabs := (stop_C.map (ck0 true stop_Z),[],[[]],[9,11,14,18,19,23,25,26,31,33,35,39,43,45,46,49,50,54,61,62,63],[1,2,3,6,7,8,10,12,13,15,16,17,21,24,29,38,42,47,48,52,56,60])
def stop_PM : LN := [512,2048,16384,262144,524288,8388608,33554432,67108864,2147483648,8589934592,34359738368,549755813888,8796093022208,35184372088832,70368744177664,562949953421312,1125899906842624,18014398509481984,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_QM : LN := [2,4,8,64,128,256,1024,4096,8192,32768,65536,131072,2097152,16777216,536870912,274877906944,4398046511104,140737488355328,281474976710656,4503599627370496,72057594037927936,1152921504606846976]
def stop_C16 := p8 stop_t.cuts
def stop_K16 := p8 (stop_t.kws.map qv0)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : kx0 true stop_R stop_T stop_E stop_t 121 121 4194303 21 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,1099511889920,70368760954884,4503600701112576,288230444871204864,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4398046511103]) stop_PM stop_QM stop_C16 stop_K16 := vx0 stop_B (pk0 stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_P : LLN := [[30,20,13,14,15,7,39,12,11,29,17,19,67,16,37,28],[64,36,44,88,0,26,18,54,68,50,9,62,80,77,52,57],[69,74,109,49,42,89,4,81,82,25,3,23,76,97,40,43],[27,34,38,94,5,22,96,121,32,31,33,130,103,55,132,56],[58,59,72,79,122,125,133,101,123,127,136,45,73,84,100,119],[126,128,35,131,41,134,135,47,146,70,99,124,21,129,138,147],[148,78,85,170,115,2,8,137,48,145,177,112,113,1,51,140],[142,144,65,75,153,155,158,162,164,173,174,175,176,178,182,187],[188,190,6,139,141,143,71,151,152,154,156,157,159,160,161,168],[169,172,179,180,181,183,189,193,195,104,206,120,46,53,150,92],[163,165,166,167,171,184,185,186,191,192,194,196,199,200,201,202],[116,10,61,63,149,86,87,93,102,197,198,203,204,208,209,211],[212,213,215,106,217,218,221,110,111,114,24,60,66,83,90,91],[95,98,205,207,210,214,105,216,107,219,220,222,223,108,224,225],[117,118]]
def stop_d_4 : LLN := [[w37,w3,w133,w1,w10],[w37,w3,w133,w15,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : m9 true stop_T 4 stop_d_4 := jx0 (nl := 0) (nx := []) (gx0 stop_P 0 []) stop_cfg (r5 true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := p8 stop_d_4
theorem stop_n_4 : 2 = stop_d_4.length := rfl
def stop_d_5 : LLN := [[w134,w5,w3,w15,w10,w135],[w136,w5,w3,w15,w10,w135],[w2,w37,w137,w3,w15,w10],[w5,w3,w15,w9,w138,w135],[w139,w5,w140,w3,w10,w135],[w141,w139,w5,w3,w15,w135],[w19,w37,w137,w3,w15,w10],[w141,w5,w142,w3,w15,w135],[w31,w37,w137,w3,w15,w10],[w143,w37,w137,w3,w15,w10],[w141,w37,w137,w5,w3,w15],[w37,w137,w140,w3,w1,w10],[w37,w137,w20,w3,w15,w10],[w144,w37,w137,w3,w1,w10],[w141,w37,w137,w3,w15,w1],[w141,w37,w137,w3,w15],[w37,w137,w140,w3,w15,w10],[w145,w37,w3,w15,w10,w135],[w5,w3,w133,w1,w9,w10],[w146,w137,w3,w1,w9,w10],[w5,w3,w133,w15,w9,w10],[w147,w5,w140,w32,w1,w9],[w148,w3,w1,w9,w10,w135],[w5,w83,w3,w149,w10,w135],[w18,w150,w151,w3,w10,w135],[w152,w5,w3,w15,w9,w135],[w5,w153,w3,w15,w9,w135],[w147,w5,w140,w32,w15,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : m9 true stop_T 5 stop_d_5 := jx0 (nl := 2) (nx := stop_x_4) (gx0 stop_P 24 [14824895582764679067,14487849912727739805,18427374600080574939,3002806119]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := p8 stop_d_5
theorem stop_n_5 : 28 = stop_d_5.length := rfl
def stop_d_6_0 : LLN := [[w154,w5,w3,w1,w9,w10,w135],[w134,w5,w3,w1,w9,w10,w135],[w155,w137,w5,w3,w1,w9,w10],[w155,w5,w3,w15,w9,w10,w135],[w136,w5,w3,w1,w9,w10,w135],[w23,w5,w3,w15,w9,w10,w135],[w150,w31,w3,w1,w9,w10,w135],[w156,w5,w3,w1,w9,w10,w135],[w157,w31,w5,w3,w1,w9,w10],[w31,w137,w5,w3,w1,w9,w10],[w158,w5,w3,w1,w9,w10,w135],[w2,w37,w137,w3,w1,w9,w10],[w2,w37,w5,w3,w15,w10,w135],[w2,w137,w5,w3,w15,w9,w10],[w18,w2,w137,w5,w3,w9,w10],[w154,w5,w3,w15,w9,w10,w135],[w159,w5,w3,w15,w9,w10,w135],[w5,w160,w3,w1,w9,w10,w135],[w5,w161,w3,w15,w9,w10,w135],[w5,w162,w3,w15,w1,w10,w135],[w5,w162,w3,w15,w10,w135],[w5,w160,w3,w15,w9,w10,w135],[w5,w163,w3,w1,w9,w10,w135],[w0,w5,w3,w15,w9,w10,w135],[w164,w5,w3,w1,w9,w10,w135],[w143,w137,w5,w3,w1,w9,w10],[w143,w5,w20,w3,w9,w10,w135],[w141,w143,w5,w3,w1,w9,w135],[w165,w5,w3,w1,w9,w10,w135],[w139,w5,w20,w3,w9,w10,w135],[w139,w5,w83,w3,w1,w10,w135],[w141,w139,w5,w3,w1,w9,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : m9 true stop_T 6 stop_d_6_0 := jx0 (nl := 28) (nx := stop_x_5) (gx0 stop_P 58 [17550799889023947384,14775977200338896016,2453112708918131611,12767444332246602035,5345668281823539008,6749592712105750739,1311]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : LLN := [[w139,w5,w3,w15,w10,w135],[w19,w37,w5,w3,w15,w10,w135],[w19,w5,w140,w3,w9,w10,w135],[w166,w5,w3,w1,w9,w10,w135],[w141,w19,w5,w3,w15,w9,w135],[w167,w5,w3,w1,w9,w10,w135],[w168,w5,w3,w15,w9,w10,w135],[w5,w142,w83,w3,w1,w10,w135],[w141,w5,w142,w3,w1,w9,w135],[w5,w142,w3,w15,w10,w135],[w5,w3,w169,w1,w9,w10,w135],[w141,w22,w5,w3,w15,w9,w135],[w31,w37,w137,w3,w1,w9,w10],[w31,w37,w5,w3,w15,w10,w135],[w5,w170,w3,w1,w9,w10,w135],[w171,w5,w20,w1,w9,w10,w135],[w143,w37,w137,w3,w1,w9,w10],[w143,w37,w5,w3,w15,w10,w135],[w172,w5,w3,w1,w9,w10,w135],[w141,w173,w5,w3,w1,w9,w135],[w37,w137,w5,w83,w3,w1,w10],[w141,w37,w137,w5,w3,w1,w9],[w37,w137,w5,w3,w15,w1,w10],[w37,w137,w5,w3,w15,w10],[w37,w137,w20,w3,w1,w9,w10],[w37,w137,w83,w3,w1,w10],[w141,w37,w137,w3,w1,w9],[w37,w137,w3,w15,w1,w10],[w37,w137,w3,w15,w10],[w37,w5,w140,w3,w1,w10,w135],[w37,w5,w20,w3,w15,w10,w135],[w37,w83,w3,w174,w1,w10,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : m9 true stop_T 6 stop_d_6_1 := jx0 (nl := 28) (nx := stop_x_5) (gx0 stop_P 228 [13021226696516350434,3371315950809837744,17674991407817690915,12768657077400008785,6306763433548325140,2520447878585672181,1083999867983476511,7732956722313120544,13121186803400509471,13555007056518559337,9364414180472455409,4395527989788238607,2251115887924580849,15371864536192710249,6249506808866128851,17704199701321309501,1716153963959965168,12902737605094587323,7399965852654481652,7618320795979732309,1519913201246671407,14248469740362054677,6612792528385879899,2247568549853515535,657269291199035312]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : LLN := [[w150,w37,w83,w3,w1,w10,w135],[w144,w37,w5,w3,w1,w10,w135],[w141,w37,w5,w3,w15,w1,w135],[w141,w37,w5,w3,w15,w135],[w37,w5,w140,w3,w15,w10,w135],[w175,w5,w3,w1,w9,w10,w135],[w176,w5,w20,w3,w9,w10,w135],[w141,w176,w5,w3,w1,w9,w135],[w177,w137,w20,w3,w1,w9,w10],[w141,w177,w137,w3,w1,w9],[w137,w5,w140,w3,w1,w9,w10],[w137,w5,w20,w3,w15,w9,w10],[w150,w137,w5,w3,w1,w9,w10],[w144,w137,w5,w3,w1,w9,w10],[w18,w137,w5,w83,w3,w10],[w141,w137,w5,w3,w15,w1,w9],[w141,w137,w5,w3,w15,w9],[w141,w18,w137,w5,w3,w9],[w143,w137,w5,w3,w15,w9,w10],[w137,w5,w140,w3,w15,w9,w10],[w145,w5,w3,w1,w9,w10,w135],[w144,w5,w140,w3,w9,w10,w135],[w147,w5,w140,w3,w1,w9,w10],[w31,w3,w174,w1,w9,w10,w135],[w18,w31,w5,w83,w3,w10,w135],[w5,w83,w3,w178,w9,w10,w135],[w18,w5,w83,w3,w174,w10,w135],[w150,w151,w3,w1,w9,w10,w135],[w18,w150,w5,w83,w3,w10,w135],[w5,w3,w179,w1,w9,w10,w135],[w18,w151,w5,w83,w3,w10,w135],[w146,w5,w3,w1,w9,w10,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : m9 true stop_T 6 stop_d_6_2 := jx0 (nl := 28) (nx := stop_x_5) (gx0 stop_P 155 [10118412959534414111,4610837800690801439,13563981141918036979,13383624501835052977,8028604896250167803,17835650158703138482,8779682515070459184,13238137186659090184,12830510111797001399,6679653424683597759,6761257431866067743,6149882303244410845,14650479033966970315,10732094453498336783,5496774985277779899,1088269890000748703,14656964711182975218,2374539494984925131,13978663052713851471,18428218681232133240,278407]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : LLN := [[w141,w143,w5,w3,w15,w9,w135],[w141,w180,w5,w3,w15,w9,w135],[w164,w5,w3,w15,w9,w10,w135],[w139,w143,w5,w3,w15,w10,w135],[w143,w5,w140,w3,w9,w10,w135],[w181,w5,w3,w15,w9,w10,w135],[w5,w3,w15,w9,w182,w135],[w145,w5,w3,w15,w9,w10,w135],[w147,w5,w140,w3,w15,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : m9 true stop_T 6 stop_d_6_3 := jx0 (nl := 28) (nx := stop_x_5) (gx0 stop_P 32 [3305578491482060063,2259169952048396095,11461955523007430173,12896536025009698737,11728175]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : LLN := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3))
theorem stop_l_6 : m9 true stop_T 6 stop_d_6 := (r6 (r6 stop_l_6_0 stop_l_6_1) (r6 stop_l_6_2 stop_l_6_3))
def stop_x_6 := p8 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 105 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : LLN := [[w155,w2,w5,w3,w1,w9,w10,w135],[w155,w5,w3,w1,w9,w10,w135],[w23,w5,w3,w1,w9,w10,w135],[w31,w2,w5,w3,w1,w9,w10,w135],[w31,w5,w3,w1,w9,w10,w135],[w183,w5,w3,w1,w9,w10,w135],[w2,w19,w5,w3,w1,w9,w10,w135],[w2,w37,w5,w3,w1,w9,w10,w135],[w2,w137,w5,w3,w1,w9,w10],[w184,w2,w5,w3,w1,w9,w10],[w2,w5,w3,w15,w1,w9,w10,w135],[w2,w5,w3,w15,w9,w10,w135],[w18,w2,w5,w3,w9,w10,w135],[w5,w161,w3,w1,w9,w10,w135],[w5,w162,w3,w1,w9,w10,w135],[w4,w5,w3,w15,w1,w9,w10,w135],[w4,w5,w3,w15,w9,w10,w135],[w18,w4,w5,w3,w9,w10,w135],[w155,w19,w5,w3,w1,w9,w10,w135],[w0,w5,w3,w1,w9,w10,w135],[w143,w19,w5,w3,w1,w9,w10,w135],[w143,w5,w3,w1,w9,w10,w135],[w139,w5,w3,w1,w9,w10,w135],[w19,w37,w5,w3,w1,w9,w10,w135],[w19,w5,w20,w3,w9,w10,w135],[w19,w5,w83,w3,w1,w9,w10,w135],[w141,w19,w5,w3,w1,w9,w135],[w19,w5,w3,w15,w9,w10,w135],[w168,w5,w3,w1,w9,w10,w135],[w5,w142,w3,w1,w9,w10,w135],[w22,w5,w83,w3,w1,w9,w10,w135],[w141,w22,w5,w3,w1,w9,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : m9 true stop_T 7 stop_d_7_0 := jx0 (nl := 105) (nx := stop_x_6) (gx0 stop_P 802 [11578956641707538354,2007438970366147802,215536945710725255,3721602786698339420,12072023848635185679,13039013791868985182,1666297754200010993,7812649872182619345,69649867726702363,4630602068219685900,9507574672165841412,4543582674740605370,4846085081099552200,3132402734898025635,70433872272338987,3100463486445148774,12695919684858589471,8140123883096371890,11581670546981583403,11532171608726311180,3433067539096193696,1085732876023099936,13045858350488925375,14177819378946102709,6582869170001219348,6632777902050123356,14198779852123523932,6986507237335192001,13889600201978330289,6637747454022304193,12803930773027556164,13668633465035275696,16159834495997674749,1945574981347066049,7812644499824424641,337888792747643967,14754987790250939183,1530965148973469885,1247878736017175345,1495496190992698523,802378579179166494,6634102077164227346,2256568486107091761,1282137310193840402,839837888177881372,793830198392144395,9831833790303588147,12901515498993475767,17603678916007997716,2012242734421316066,10677880772503894151,802541150372442092,10425870568541224772,831055655170993179,14191039715671216503,1012065239129456329,806762917910202860,12701347367706328850,782169960120104000,14573404902676003707,850577639259368890,17920566171316305743,15802527794957446217,7771881291704494862,12370083970733649771,13741730870724422493,14177383453980753597,3678192963605324788,11221667138694805771,9195874370767076251,14493153142694475964,11837078319600810174,9735623483813215039,3873482341045493880,1337872877721879090,8684941111425237282,1280132334375211615,15158900012612521681,5578742698845190352,11835713511058890271,7740339712404254571,10092122276044148395,63304592235]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : LLN := [[w22,w5,w3,w15,w9,w10,w135],[w31,w37,w5,w3,w1,w9,w10,w135],[w171,w5,w3,w1,w9,w10,w135],[w143,w37,w5,w3,w1,w9,w10,w135],[w173,w5,w3,w1,w9,w10,w135],[w37,w137,w5,w3,w1,w9,w10],[w37,w137,w3,w1,w9,w10],[w37,w5,w20,w3,w1,w9,w10,w135],[w37,w5,w83,w3,w1,w10,w135],[w141,w37,w5,w3,w1,w9,w135],[w37,w5,w3,w15,w1,w10,w135],[w37,w5,w3,w15,w10,w135],[w185,w5,w3,w1,w9,w10,w135],[w176,w5,w3,w1,w9,w10,w135],[w177,w137,w3,w1,w9,w10],[w177,w5,w20,w3,w1,w9,w10,w135],[w141,w177,w5,w3,w1,w9,w135],[w137,w5,w20,w3,w1,w9,w10],[w137,w5,w83,w3,w1,w9,w10],[w141,w137,w5,w3,w1,w9],[w137,w5,w3,w15,w1,w9,w10],[w137,w5,w3,w15,w9,w10],[w18,w137,w5,w3,w9,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : m9 true stop_T 7 stop_d_7_1 := jx0 (nl := 105) (nx := stop_x_6) (gx0 stop_P 866 [10462760309991194914,1521884363591201553,5409137388135696817,2254246376642630113,4861343804687252903,12701286122497556788,5040057365783320257,1203782788317974892,8017554274318767601,9735408905443477785,8684929536171827576,12951542268555169542,15424777981945249811,35195912729932022,14331562992192192608,11269802111087408121,17383117649152563302,15103975562719777109,7410629029588620246,15552019331710479662,11258326837834698595,3344309100180920159,14801574846023892380,18387955589032712113,307374223804986164,12029128956263994433,17497134990742195055,18116975002746041233,14183741145874787579,5099574266321028310,13165815617918531268,17777210443173639638,17565944909978885619,2450859538141625412,700785979070885634,13476161593912871755,11071529264916650079,6854359010770022703,3691748526929605113,1338158629713287023,1085624459754151701,1520414678362173211,12796410655208578847,17659451534594478809,11221656698373615601,11212761714495175579,17295004869341066683,9509943955421799012,912718637641008923,10376491755530039820,8684941107019844386,837229640339092448,2163555222868257803,17632915387626201887,11868318034744698417,2185343541765362150,12526465928922857958,9508460765221616655,7749687412102653261,12748202591042059887,2807630890333361622,8852620855356079983,13903663247967451003,18387981464776674575,15543731418942880709,12876832240139682497,15253831761299765714,10196070374275117264,17359107175688342827,4311619083488786147,12814238280136490811,7362025660663685810,3192415850847532667,5560867044176259917,3102605541934648620,6151280876364610862,17778178007305694141,6785788803028574195,14755058519874466431,7909362989516934012,4268224906728906716,12879555403288282353,2879291354050458292,7184281360344867766,13478935289945984571,16635377057548516172,644379896765636034,5973626839899706545,5901488247981797713,2189282743166402334,1084841883034115643,2242319714690579638,1726590688128256795,455398287925465574]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : LLN := [[w184,w141,w5,w3,w1,w9],[w5,w140,w3,w1,w9,w10,w135],[w5,w20,w3,w15,w9,w10,w135],[w31,w5,w83,w3,w1,w9,w10,w135],[w5,w83,w3,w174,w1,w9,w10,w135],[w150,w5,w83,w3,w1,w9,w10,w135],[w150,w5,w3,w1,w9,w10,w135],[w151,w5,w83,w3,w1,w9,w10,w135],[w5,w140,w83,w3,w1,w9,w10,w135],[w144,w5,w83,w3,w1,w9,w10,w135],[w144,w5,w3,w1,w9,w10,w135],[w18,w5,w83,w3,w10,w135],[w141,w5,w3,w15,w1,w9,w135],[w141,w5,w3,w15,w9,w135],[w141,w18,w5,w3,w9,w135],[w143,w5,w3,w15,w9,w10,w135],[w180,w5,w3,w15,w9,w10,w135],[w5,w140,w3,w15,w9,w10,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : m9 true stop_T 7 stop_d_7_2 := jx0 (nl := 105) (nx := stop_x_6) (gx0 stop_P 650 [13166290684768632491,9291224423867580662,7776427840452868702,11605671852352760636,2227941423381979407,17957252096742518989,13238883010985484245,9839907177835639223,142379835611117727,4583197102990663003,10677782657799176082,4847476461763795551,6541895394775485507,5425634383467207515,2494249832677749835,17929069881157463469,17550378213203382056,1657253981126586408,3748278078245476767,13815758709899333115,3765867873760690687,2241459133015535439,8687365031674495484,18167364728038685519,2284728124178333633,17333525298528678391,13020602481375968088,144044541762654423,15204081672442360492,6860182666987130796,3394382250257368511,9195347102637216509,14785164722154801407,18001725090571056378,2025629913149373320,8920255147216252107,12885378506287072684,17766499265924579575,5891206515046161528,1093566508528301071,2374539747885658932,11480174608061173755,1138074753224719549,15399306925641260210,5977893806705792436,4606033454762770283,6576872504692589821,15620952275570443700,13742951247988308661,16555179238367415774,15941710497680414033,10329934061146864892,6147198712717194233,4394664653818676165,5500368818549840861,18220736071182646493,14667187077185920508,14219494723019377899,1138109969305260483,14751767872589581493,16956326116920833976,13964744016432336780,1103650736630383955,14644673668062445237,1105088124477552143,16858315698748476245,13109112483432341265,9435405480277686715,11024470734108821753,17387291052919933337,1945222008318038282,15905326079461643537,1205434098849722641,11209199640409746161,5497571221108136799,18137503522227858508,14829144864373644261,6557797228684293300,10125557092882845]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : LLN := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : m9 true stop_T 7 stop_d_7 := (r6 stop_l_7_0 (r6 stop_l_7_1 stop_l_7_2))
def stop_x_7 := p8 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 73 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : LLN := [[w2,w5,w3,w1,w9,w10,w135],[w4,w5,w3,w1,w9,w10,w135],[w19,w5,w3,w1,w9,w10,w135],[w22,w5,w3,w1,w9,w10,w135],[w37,w5,w3,w1,w9,w10,w135],[w177,w5,w3,w1,w9,w10,w135],[w137,w5,w3,w1,w9,w10],[w184,w5,w3,w1,w9,w10],[w5,w20,w3,w1,w9,w10,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : m9 true stop_T 8 stop_d_8_0 := jx0 (nl := 73) (nx := stop_x_7) (gx0 stop_P 687 [11699272734207115748,18028124443527806223,2241562156935621713,1081959550402136689,13847443780534295566,4346301331349255,13890723097066082276,17374654800052662517,3205450418200448880,1093268562357842207,144119594243715783,801362570115686146,9799956050425135131,71497822435213440,17343674632211795940,17346897144212827186,10312274578959502296,9579757274088090653,163238671078701327,5695709035102180594,1948666673853742522,17801464061863358783,650276482111615200,10016356401112412379,11366275249037320331,15799469433916742619,16286131029904858763,153789292067200434,3458799876417258496,4097887088078896,16174397138761969691,2039882330015670305,12488448759488716705,16283295052793952907,3683534483409805009,11813301105634305267,217845315952443215,7861896168208447939,486496473660100567,10588134264455890495,3313806410188584656,3701737657452590800,11296143624014634014,15272646364865887597,16129318573584270051,18274532211101152991,7999523236217056765,12695708299472011270,9799956050424987393,16153901921381843072,838900081912394227,6151780727252131386,6336763954578957087,3266766741867016693,12876406917155992053,98995561188900610,3135332297978965766,2097880704442379067,13780984016358284587,15254206173538106211,17294101743981174113,17306492037763739664,1120007592628908130,3414556514983146193,15614277965774262518,8903892173952772274,3327915912967407536,8970093236866670366,1120179893070204716,4122974195353010764,3174611655521512571,5150863261217591067,2802464912941400606,14395688875305345615,14614968108481102066,49394]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : LLN := [[w5,w83,w3,w1,w9,w10,w135],[w141,w5,w3,w1,w9,w135],[w5,w3,w15,w1,w9,w10,w135],[w5,w3,w15,w9,w10,w135],[w18,w5,w3,w9,w10,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : m9 true stop_T 8 stop_d_8_1 := jx0 (nl := 73) (nx := stop_x_7) (gx0 stop_P 346 [3817186648741967711,4345861292421286495,8038177425443402591,18045716211950473433,6072196980806330866,18090248120299322395,4854396062239559048,17558477452692092190,10163794834759337284,3205592413094598115,3236729669385727100,13667206323165211772,14122531881186685412,12370092933794184252,16984751292004684111,15842179955146353468,1106578747283913403,3395882666517938079,17662613540411747877,13604475348054187841,5024129617945927112,4752738197742691570,15910316830289255259,6061732171323925042,16317870538409630747,13988815900779930161,14212452103406494253,8053269244433914972,2256835387758934429,3300237975262413300,2256834870783008732,14757396328031303092,14757412332851503661,16347042749645972444,3688197529393422903,357806717905859870,3769292090469642783,3411000749927626014,500431116442739191,7899822641891]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : LLN := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : m9 true stop_T 8 stop_d_8 := (r6 stop_l_8_0 stop_l_8_1)
def stop_x_8 := p8 stop_d_8
theorem stop_n_8 : 14 = stop_d_8.length := rfl
def stop_d_9 : LLN := [[w5,w3,w1,w9,w10,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : m9 true stop_T 9 stop_d_9 := jx0 (nl := 14) (nx := stop_x_8) (gx0 stop_P 62 [17307090173935174861,10236525692256727968,3747263326014890488,5208210792515744180,12834029624726975247,4050761035167573793,7707]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := r8 stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 17216815707330464256
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [12, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 7]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := vh0 wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact kb0 (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 9) (p1 := 13) (p2 := 45) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130702__k12

theorem PEqualNP.Outside.V_meta_130702__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216815707330464256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216815707330464256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130702__k12.upper, PEqualNP.Outside.V_meta_130702__k12.lower⟩
