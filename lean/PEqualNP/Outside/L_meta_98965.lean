import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_98965 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (240678006052294655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18441339462956648584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [13, 17]⟩, ⟨.not, [18]⟩], 19⟩, ?_, ?_, ?_, 19, 16, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · intro k g h a ha
    rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_|_|k
    all_goals simp at h
    all_goals (subst h; simp at ha; omega)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
