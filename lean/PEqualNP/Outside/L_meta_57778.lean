import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57778 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (34630321561 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or,[4,5]⟩, ⟨.or,[2,3]⟩, ⟨.or,[0,3]⟩,
    ⟨.or,[1,2]⟩, ⟨.and,[8,9]⟩, ⟨.or,[1,4]⟩, ⟨.and,[6,7]⟩,
    ⟨.or,[0,11]⟩, ⟨.or,[5,10]⟩, ⟨.and,[13,14]⟩, ⟨.or,[12,15]⟩,
    ⟨.not,[16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
