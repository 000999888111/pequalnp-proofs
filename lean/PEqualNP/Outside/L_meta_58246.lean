import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58246 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584764 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or,[4,5]⟩, ⟨.and,[1,5]⟩, ⟨.or,[0,7]⟩,
    ⟨.or,[2,3]⟩, ⟨.or,[1,9]⟩, ⟨.and,[6,10]⟩, ⟨.or,[5,11]⟩,
    ⟨.not,[8]⟩, ⟨.or,[6,9]⟩, ⟨.and,[8,14]⟩, ⟨.or,[0,12]⟩,
    ⟨.not,[16]⟩, ⟨.or,[15,17]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
