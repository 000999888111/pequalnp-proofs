import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99119 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (134609852255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446743664221792416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [10, 17]⟩,
    ⟨.not, [18]⟩
  ], 19⟩, ?_, by decide, ?_, 19, 17, by decide, by decide, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g hk a ha
    have hk' : k < 14 := by
      by_contra h
      rw [List.getElem?_eq_none (by simp; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp at hk <;> subst hk <;> simp at ha <;> omega
  · decide +kernel
  · decide +kernel
