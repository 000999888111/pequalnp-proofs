import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57396 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215224 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.not,[2]⟩, ⟨.and,[1,2]⟩, ⟨.and,[4,6]⟩,
    ⟨.not,[3]⟩, ⟨.or,[5,8]⟩, ⟨.or,[7,10]⟩, ⟨.and,[0,9]⟩,
    ⟨.or,[1,12]⟩, ⟨.or,[10,13]⟩, ⟨.and,[11,13]⟩, ⟨.not,[14]⟩,
    ⟨.or,[15,16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
