import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58900

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.and, [2, 4]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.and, [16, 18]⟩], output := 19 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58900

theorem PEqualNP.Outside.L_meta_58900 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182454 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58900.c1, PEqualNP.Outside.L_meta_58900.f1, by decide, by decide⟩
