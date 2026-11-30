import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99089 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (4222189163200319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18442521884277915840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [14]⟩], 15⟩, ?_, ?_, ?_, 15, 11, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · intro k g hk a ha
    rcases k with _|_|_|_|_|_|_|_|_|_|k <;> simp at hk <;> subst hk <;> simp at ha <;> omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
