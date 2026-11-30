import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99023 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (240678006052294655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (17917835691505545216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.not, [14]⟩
  ], 17⟩, ?_, by decide, ?_, 17, 16, by decide, by decide, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g hk a ha
    have hk' : k < 12 := by
      by_contra h
      rw [List.getElem?_eq_none (by simp; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp at hk <;> subst hk <;> simp at ha <;> omega
  · decide +kernel
  · decide +kernel
