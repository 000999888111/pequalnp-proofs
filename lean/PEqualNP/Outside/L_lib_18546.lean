import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_18546

private theorem alternatingColors : ∀ k a b d : ZMod 3,
    a ≠ k → b ≠ k → d ≠ k → a ≠ b → b ≠ d → a = d := by
  change ∀ k a b d : Fin 3, a ≠ k → b ≠ k → d ≠ k → a ≠ b → b ≠ d → a = d
  intro k a b d
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases d <;> decide +kernel

private theorem singletonSum : ∀ k a b : ZMod 3,
    a ≠ k → b ≠ k → a ≠ b → k + a + b + a + b + k = 0 := by
  change ∀ k a b : Fin 3, a ≠ k → b ≠ k → a ≠ b → k + a + b + a + b + k = 0
  intro k a b
  fin_cases k <;> fin_cases a <;> fin_cases b <;> decide +kernel

private theorem colorOnFive (c : Fin 5 → ZMod 3)
    (proper : ∀ i, c i ≠ c (i + 1)) (k : ZMod 3) : ∃ i, c i = k := by
  by_contra missing
  have absent (i : Fin 5) : c i ≠ k := fun hi => missing ⟨i, hi⟩
  have h02 := alternatingColors k (c 0) (c 1) (c 2)
    (absent 0) (absent 1) (absent 2) (proper 0) (proper 1)
  have h24 := alternatingColors k (c 2) (c 3) (c 4)
    (absent 2) (absent 3) (absent 4) (proper 2) (proper 3)
  exact proper 4 (h02.trans h24).symm

private theorem colorOnSeven (c : Fin 7 → ZMod 3)
    (proper : ∀ i, c i ≠ c (i + 1)) (k : ZMod 3) : ∃ i, c i = k := by
  by_contra missing
  have absent (i : Fin 7) : c i ≠ k := fun hi => missing ⟨i, hi⟩
  have h02 := alternatingColors k (c 0) (c 1) (c 2)
    (absent 0) (absent 1) (absent 2) (proper 0) (proper 1)
  have h24 := alternatingColors k (c 2) (c 3) (c 4)
    (absent 2) (absent 3) (absent 4) (proper 2) (proper 3)
  have h46 := alternatingColors k (c 4) (c 5) (c 6)
    (absent 4) (absent 5) (absent 6) (proper 4) (proper 5)
  exact proper 6 (h02.trans (h24.trans h46)).symm

private def separated {n : Nat} [NeZero n] (i j : Fin n) : Prop :=
  i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i

private def separatedBool {n : Nat} [NeZero n] (i j : Fin n) : Bool :=
  (i != j) && (i + 1 != j) && (j + 1 != i)

private theorem separatedBoolOf {n : Nat} [NeZero n] {i j : Fin n}
    (h : separated i j) : separatedBool i j = true := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [separatedBool, h1, h2, h3]

private theorem separatedOfEqual {n : Nat} [NeZero n] (c : Fin n → ZMod 3)
    (proper : ∀ i, c i ≠ c (i + 1)) {i j : Fin n} (different : i ≠ j)
    (same : c i = c j) : separated i j := by
  refine ⟨different, ?_, ?_⟩
  · intro h
    apply proper i
    rw [h]
    exact same
  · intro h
    apply proper j
    rw [h]
    exact same.symm

private theorem noThreeOnFive : ∀ a b d : Fin 5,
    separated a b → separated a d → separated b d → False := by
  intro a b d hab had hbd
  have check : ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>
      (List.finRange 5).all fun k => !(separatedBool i j && separatedBool i k && separatedBool j k)) = true := by
    decide +kernel
  have first := List.all_eq_true.mp check a (by simp)
  have second := List.all_eq_true.mp first b (by simp)
  have third := List.all_eq_true.mp second d (by simp)
  simp [separatedBoolOf hab, separatedBoolOf had, separatedBoolOf hbd] at third

private theorem noFourOnSeven : ∀ a b d e : Fin 7,
    separated a b → separated a d → separated a e →
    separated b d → separated b e → separated d e → False := by
  intro a b d e hab had hae hbd hbe hde
  have check : ((List.finRange 7).all fun i => (List.finRange 7).all fun j =>
      (List.finRange 7).all fun k => (List.finRange 7).all fun l =>
        !(separatedBool i j && separatedBool i k && separatedBool i l &&
          separatedBool j k && separatedBool j l && separatedBool k l)) = true := by
    decide +kernel
  have first := List.all_eq_true.mp check a (by simp)
  have second := List.all_eq_true.mp first b (by simp)
  have third := List.all_eq_true.mp second d (by simp)
  have fourth := List.all_eq_true.mp third e (by simp)
  simp [separatedBoolOf hab, separatedBoolOf had, separatedBoolOf hae,
    separatedBoolOf hbd, separatedBoolOf hbe, separatedBoolOf hde] at fourth

private theorem offsets : ∀ i : Fin 5, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 3 ≠ i ∧ i + 4 ≠ i := by
  intro i
  fin_cases i <;> decide +kernel

private theorem sumOnFive (c : Fin 5 → ZMod 3) (i : Fin 5) :
    (Finset.univ : Finset (Fin 5)).sum c =
      c i + c (i + 1) + c (i + 2) + c (i + 3) + c (i + 4) := by
  fin_cases i <;> simp [Fin.sum_univ_succ] <;> abel

end PEqualNP.Outside.L_lib_18546

theorem PEqualNP.Outside.L_lib_18546 :
  (∀ (c : Fin 5 → ZMod 3), (∀ i : Fin 5, c i ≠ c (i + 1)) →
  (∀ (i0 : Fin 5) (k : ZMod 3), (∀ j : Fin 5, j ≠ i0 → c j ≠ k) →
    c i0 = k ∧ (Finset.univ : Finset (Fin 5)).sum c + k = 0) ∧
  (∀ (i1 i2 : Fin 5) (k : ZMod 3), i1 ≠ i2 → c i1 = k → c i2 = k →
    ∀ j : Fin 5, j ≠ i1 → j ≠ i2 → c j ≠ k)) ∧
(∀ (c : Fin 7 → ZMod 3), (∀ i : Fin 7, c i ≠ c (i + 1)) →
  (∀ (i0 : Fin 7) (k : ZMod 3), (∀ j : Fin 7, j ≠ i0 → c j ≠ k) → c i0 = k) ∧
  (∀ (i1 i2 i3 : Fin 7) (k : ZMod 3), i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
    c i1 = k → c i2 = k → c i3 = k →
    ∀ j : Fin 7, j ≠ i1 → j ≠ i2 → j ≠ i3 → c j ≠ k)) := by
  constructor
  · intro c proper
    constructor
    · intro i0 k avoid
      obtain ⟨j, hj⟩ := PEqualNP.Outside.L_lib_18546.colorOnFive c proper k
      have hj0 : j = i0 := by
        by_contra different
        exact avoid j different hj
      have base : c i0 = k := hj0 ▸ hj
      refine ⟨base, ?_⟩
      obtain ⟨o1, o2, o3, o4⟩ := PEqualNP.Outside.L_lib_18546.offsets i0
      have d12 : c (i0 + 1) ≠ c (i0 + 2) := by
        simpa only [add_assoc, (show (1 : Fin 5) + 1 = 2 by decide)] using proper (i0 + 1)
      have d23 : c (i0 + 2) ≠ c (i0 + 3) := by
        simpa only [add_assoc, (show (2 : Fin 5) + 1 = 3 by decide)] using proper (i0 + 2)
      have d34 : c (i0 + 3) ≠ c (i0 + 4) := by
        simpa only [add_assoc, (show (3 : Fin 5) + 1 = 4 by decide)] using proper (i0 + 3)
      have h13 := PEqualNP.Outside.L_lib_18546.alternatingColors k (c (i0 + 1)) (c (i0 + 2)) (c (i0 + 3))
        (avoid _ o1) (avoid _ o2) (avoid _ o3) d12 d23
      have h24 := PEqualNP.Outside.L_lib_18546.alternatingColors k (c (i0 + 2)) (c (i0 + 3)) (c (i0 + 4))
        (avoid _ o2) (avoid _ o3) (avoid _ o4) d23 d34
      rw [PEqualNP.Outside.L_lib_18546.sumOnFive c i0, base, ← h13, ← h24]
      exact PEqualNP.Outside.L_lib_18546.singletonSum k (c (i0 + 1)) (c (i0 + 2)) (avoid _ o1) (avoid _ o2) d12
    · intro i1 i2 k d12 h1 h2 j dj1 dj2 hj
      exact PEqualNP.Outside.L_lib_18546.noThreeOnFive i1 i2 j
        (PEqualNP.Outside.L_lib_18546.separatedOfEqual c proper d12 (h1.trans h2.symm))
        (PEqualNP.Outside.L_lib_18546.separatedOfEqual c proper dj1.symm (h1.trans hj.symm))
        (PEqualNP.Outside.L_lib_18546.separatedOfEqual c proper dj2.symm (h2.trans hj.symm))
  · intro c proper
    constructor
    · intro i0 k avoid
      obtain ⟨j, hj⟩ := PEqualNP.Outside.L_lib_18546.colorOnSeven c proper k
      have hj0 : j = i0 := by
        by_contra different
        exact avoid j different hj
      exact hj0 ▸ hj
    · intro i1 i2 i3 k d12 d13 d23 h1 h2 h3 j dj1 dj2 dj3 hj
      exact PEqualNP.Outside.L_lib_18546.noFourOnSeven i1 i2 i3 j
        (PEqualNP.Outside.L_lib_18546.separatedOfEqual c proper d12 (h1.trans h2.symm))
        (PEqualNP.Outside.L_lib_18546.separatedOfEqual c proper d13 (h1.trans h3.symm))
        (PEqualNP.Outside.L_lib_18546.separatedOfEqual c proper dj1.symm (h1.trans hj.symm))
        (PEqualNP.Outside.L_lib_18546.separatedOfEqual c proper d23 (h2.trans h3.symm))
        (PEqualNP.Outside.L_lib_18546.separatedOfEqual c proper dj2.symm (h2.trans hj.symm))
        (PEqualNP.Outside.L_lib_18546.separatedOfEqual c proper dj3.symm (h3.trans hj.symm))
