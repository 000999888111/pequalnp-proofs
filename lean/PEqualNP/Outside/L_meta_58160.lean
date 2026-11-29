import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_meta_58160_aux

def c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [0, 3]⟩,
  ⟨.or, [1, 2]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.and, [6, 7]⟩,
  ⟨.not, [9]⟩,
  ⟨.and, [8, 10]⟩,
  ⟨.and, [2, 4]⟩,
  ⟨.and, [3, 5]⟩,
  ⟨.or, [12, 13]⟩,
  ⟨.not, [14]⟩,
  ⟨.and, [11, 15]⟩], 16⟩

theorem fan_in : PEqualNP.MetaComplexity.FanInTwo c := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c]

theorem size_bound : c.size ≤ 13 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem evaluates : ∀ i j : Fin 6, c.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442425 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

end PEqualNP.Outside.L_meta_58160_aux

theorem PEqualNP.Outside.L_meta_58160 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442425 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨PEqualNP.Outside.L_meta_58160_aux.c, PEqualNP.Outside.L_meta_58160_aux.fan_in, PEqualNP.Outside.L_meta_58160_aux.size_bound, PEqualNP.Outside.L_meta_58160_aux.evaluates⟩
