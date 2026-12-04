import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137859_aux
open PEqualNP.AndCount AndCountCircuit

private theorem agreeSide {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k))
    (i : Fin k) (f g : Fin k → Bool) (h : ∀ j, j < i → f j = g j) :
    sideTrue U B F i f = sideTrue U B F i g := by
  unfold sideTrue
  apply decide_eq_decide.mpr
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j, hj, lt, v⟩
    exact ⟨j, hj, lt, (h j lt).symm.trans v⟩
  · rintro ⟨j, hj, lt, v⟩
    exact ⟨j, hj, lt, (h j lt).trans v⟩

private theorem stableFuel {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (a b : ℕ) (i : Fin C.size) (ha : i.val < a) (hb : i.val < b) :
    C.gateValFuel U a i = C.gateValFuel U b i := by
  induction a generalizing b i with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      have earlier (j : Fin C.size) (h : j < i) :
          C.gateValFuel U a j = C.gateValFuel U b j :=
        ih b j (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ ha))
          (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hb))
      simp only [gateValFuel]
      rw [agreeSide U (C.leftVars i) (C.leftGates i) i _ _ earlier,
        agreeSide U (C.rightVars i) (C.rightGates i) i _ _ earlier]

private theorem gateRule {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  calc
    C.gateVal U i = C.gateValFuel U (C.size + 1) i :=
      stableFuel C U C.size (C.size + 1) i i.isLt (Nat.lt_succ_of_lt i.isLt)
    _ = _ := rfl

private def lhs {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) : Bool :=
  sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)

private def rhs {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) : Bool :=
  sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)

private def label (l r d : Bool) := if l = r then d else l

private def signature {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (d : Bool)
    (i : Fin C.size) := label (lhs C U i) (rhs C U i) d

private theorem combine : ∀ l r l' r' d e : Bool,
    label l r d = label l' r' e → (l = true ∨ l' = true) → (r = true ∨ r' = true) →
    ((l && r) = true ∨ (l' && r') = true) := by decide

private theorem fixedLabels : ∀ l r : Bool, label l r false = label l r true →
    (l && r) = false ∧ l = label l r false ∧ r = !(label l r false) := by decide

private theorem splitSide {n k : ℕ} (U V W B : Finset (Fin n)) (F : Finset (Fin k))
    (i : Fin k) (f g h : Fin k → Bool) (covers : ∀ v ∈ U, v ∈ V ∨ v ∈ W)
    (earlier : ∀ j, j < i → f j = true → g j = true ∨ h j = true) :
    sideTrue U B F i f = true →
      sideTrue V B F i g = true ∨ sideTrue W B F i h = true := by
  simp only [sideTrue, decide_eq_true_eq]
  rintro (⟨v, vb, vu⟩ | ⟨j, jf, ji, v⟩)
  · rcases covers v vu with a | b
    · exact Or.inl (Or.inl ⟨v, vb, a⟩)
    · exact Or.inr (Or.inl ⟨v, vb, b⟩)
  · rcases earlier j ji v with a | b
    · exact Or.inl (Or.inr ⟨j, jf, ji, a⟩)
    · exact Or.inr (Or.inr ⟨j, jf, ji, b⟩)

private theorem splitEval {n : ℕ} (C : AndCountCircuit n) (U V W : Finset (Fin n))
    (d e : Bool) (covers : ∀ v ∈ U, v ∈ V ∨ v ∈ W) (eqs : signature C V d = signature C W e) :
    C.eval U = true → C.eval V = true ∨ C.eval W = true := by
  have gates (t : ℕ) : ∀ i : Fin C.size, i.val < t →
      C.gateVal U i = true → C.gateVal V i = true ∨ C.gateVal W i = true := by
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hi gate
      have earlier (j : Fin C.size) (lt : j < i) := ih j (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hi))
      rw [gateRule, Bool.and_eq_true] at gate
      have left := splitSide U V W (C.leftVars i) (C.leftGates i) i _ _ _ covers earlier gate.1
      have right := splitSide U V W (C.rightVars i) (C.rightGates i) i _ _ _ covers earlier gate.2
      rcases combine _ _ _ _ d e (congrFun eqs i) left right with a | b
      · exact Or.inl ((gateRule C V i).trans a)
      · exact Or.inr ((gateRule C W i).trans b)
  simp only [eval, decide_eq_true_eq]
  rintro (⟨v, hv, vu⟩ | ⟨i, hi, val⟩)
  · rcases covers v vu with a | b
    · exact Or.inl (Or.inl ⟨v, hv, a⟩)
    · exact Or.inr (Or.inl ⟨v, hv, b⟩)
  · rcases gates C.size i i.isLt val with a | b
    · exact Or.inl (Or.inr ⟨i, hi, a⟩)
    · exact Or.inr (Or.inr ⟨i, hi, b⟩)

private theorem gateSupport {n k : ℕ} (s : Fin 8 → Finset (Fin n))
    (B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (val : Fin 8 → Fin k → Bool) (off : ∀ a j, val a j = false) :
    ∀ a, sideTrue (s a) B F i (val a) = true → ∃ v ∈ s a, ∀ b, v ∈ s b →
      sideTrue (s b) B F i (val b) = true := by
  simp only [sideTrue, decide_eq_true_eq]
  intro a h
  rcases h with ⟨v, hv, va⟩ | ⟨j, _, _, hj⟩
  · exact ⟨v, va, fun b vb => Or.inl ⟨v, hv, vb⟩⟩
  · rw [off a j] at hj
    contradiction

private theorem half {k : ℕ} (code : Fin 8 → Fin k → Bool) (bij : Function.Bijective code)
    (size : k = 3) (i : Fin k) :
    Fintype.card {a : Fin 8 // code a i = true} = 4 := by
  subst k
  let e := Equiv.ofBijective code bij
  have h : Fintype.card {a : Fin 8 // code a i = true} =
      Fintype.card {b : Fin 3 → Bool // b i = true} :=
    Fintype.card_congr (e.subtypeEquivOfSubtype (p := fun b => b i = true))
  exact h.trans (by fin_cases i <;> decide +kernel)

private def samples : Fin 8 → Finset (Fin 8) := ![{0, 3}, {1, 3}, {0, 2, 4}, {1, 2, 4}, {3, 5}, {0, 6}, {5, 6}, {1, 2, 7}]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem obstruction : ∀ p : Fin 8 → Bool,
    Fintype.card {a : Fin 8 // p a = true} = 4 →
    (∀ a, p a = true → ∃ v ∈ samples a, ∀ b, v ∈ samples b → p b = true) →
    (∀ a, p a = false → ∃ v ∈ samples a, ∀ b, v ∈ samples b → p b = false) →
    p 0 = p 1 := by decide +kernel

end PEqualNP.Outside.L_meta_137859_aux

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
open PEqualNP.Outside.L_meta_137859_aux in
theorem PEqualNP.Outside.L_meta_137859 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by

  intro h
  rcases h with ⟨C, _, size, test⟩
  have rows : ∀ i : Fin 8, C.eval (samples i) = false ∧
      ∀ u : Fin 8, u ∉ samples i → C.eval (insert u (samples i)) = true := by
    intro i
    apply test
    fin_cases i <;> decide +kernel
  have different : ∀ a b : Fin 8, a ≠ b → ∃ u : Fin 8, u ∈ samples b ∧ u ∉ samples a := by
    decide +kernel
  have distinguish (a b : Fin 8) (d e : Bool)
      (same : signature C (samples a) d = signature C (samples b) e) : a = b := by
    by_contra distinct
    obtain ⟨u, ub, ua⟩ := different a b distinct
    have covers : ∀ v ∈ insert u (samples a), v ∈ samples a ∨ v ∈ samples b := by
      intro v hv
      rcases Finset.mem_insert.mp hv with eq | mem
      · exact Or.inr (eq ▸ ub)
      · exact Or.inl mem
    rcases splitEval C _ _ _ d e covers same ((rows a).2 u ua) with l | r
    · rw [(rows a).1] at l
      contradiction
    · rw [(rows b).1] at r
      contradiction
  let code (a : Fin 8) := signature C (samples a) false
  have inj : Function.Injective code := fun a b h => distinguish a b false false h
  have card := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at card
  have three : C.size = 3 := by
    by_contra h
    have small : C.size ≤ 2 := by omega
    have upper : 2 ^ C.size ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) small
    omega
  have bij : Function.Bijective code :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp [three]⟩
  have same (a : Fin 8) : signature C (samples a) false = signature C (samples a) true := by
    obtain ⟨b, hb⟩ := bij.2 (signature C (samples a) true)
    have ba := distinguish b a false true hb
    subst b
    exact hb
  have facts (a : Fin 8) (i : Fin C.size) :=
    fixedLabels (lhs C (samples a) i) (rhs C (samples a) i) (congrFun (same a) i)
  have off (a : Fin 8) (i : Fin C.size) : C.gateVal (samples a) i = false :=
    (gateRule C (samples a) i).trans (facts a i).1
  have leftSide (a : Fin 8) (i : Fin C.size) : lhs C (samples a) i = code a i := (facts a i).2.1
  have rightSide (a : Fin 8) (i : Fin C.size) : rhs C (samples a) i = !(code a i) := (facts a i).2.2
  have agree (i : Fin C.size) : code 0 i = code 1 i := by
    apply obstruction (fun a => code a i) (half code bij three i)
    · intro a ha
      have support := gateSupport samples (C.leftVars i) (C.leftGates i) i (fun b => C.gateVal (samples b)) off
      obtain ⟨v, va, later⟩ := support a ((leftSide a i).trans ha)
      exact ⟨v, va, fun b vb => (leftSide b i).symm.trans (later b vb)⟩
    · intro a ha
      have yes : rhs C (samples a) i = true := by rw [rightSide, ha]; rfl
      have support := gateSupport samples (C.rightVars i) (C.rightGates i) i (fun b => C.gateVal (samples b)) off
      obtain ⟨v, va, later⟩ := support a yes
      refine ⟨v, va, ?_⟩
      intro b vb
      have hb : !(code b i) = true := (rightSide b i).symm.trans (later b vb)
      simpa using hb
  exact (by decide : (0 : Fin 8) ≠ 1) (inj (funext agree))
