import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57879

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := { gates := [⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [14, 16]⟩], output := 17 }

theorem f1 : PEqualNP.MetaComplexity.FanInTwo c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57879

theorem PEqualNP.Outside.L_meta_57879 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164006 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_57879.c1, PEqualNP.Outside.L_meta_57879.f1, by decide, by decide⟩
