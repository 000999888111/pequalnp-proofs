import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57528

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [9, 12]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.or, [13, 15]⟩], output := 16 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57528

theorem PEqualNP.Outside.L_meta_57528 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409278 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_57528.c1, PEqualNP.Outside.L_meta_57528.f1, by decide, by decide⟩
