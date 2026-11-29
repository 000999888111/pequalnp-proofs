import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59003 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584252 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or,[4,5]⟩, ⟨.and,[1,5]⟩, ⟨.or,[0,7]⟩,
    ⟨.or,[2,3]⟩, ⟨.and,[4,9]⟩, ⟨.or,[5,10]⟩, ⟨.and,[6,8]⟩,
    ⟨.or,[9,12]⟩, ⟨.or,[3,4]⟩, ⟨.and,[1,14]⟩, ⟨.or,[0,11]⟩,
    ⟨.and,[8,13]⟩, ⟨.or,[15,16]⟩, ⟨.not,[18]⟩, ⟨.or,[17,19]⟩], 20⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
