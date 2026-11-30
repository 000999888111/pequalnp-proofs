import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99069 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (219132792831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446740556041875456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [14]⟩
  ], 15⟩, ?_, by decide, ?_, 15, 13, by decide, by decide, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g hk a ha
    have hk' : k < 10 := by
      by_contra h
      rw [List.getElem?_eq_none (by simp; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp at hk <;> subst hk <;> simp at ha <;> omega
  · decide +kernel
  · decide +kernel
