import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57561_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def upperC : Circuit :=
  { gates := [{ op := GateOp.not, inputs := [1] }, { op := GateOp.or, inputs := [0, 2] }, { op := GateOp.not, inputs := [5] }, { op := GateOp.or, inputs := [4, 5] }, { op := GateOp.and, inputs := [0, 6] }, { op := GateOp.not, inputs := [7] }, { op := GateOp.or, inputs := [1, 7] }, { op := GateOp.and, inputs := [3, 8] }, { op := GateOp.or, inputs := [10, 11] }, { op := GateOp.or, inputs := [12, 13] }, { op := GateOp.or, inputs := [9, 14] }, { op := GateOp.and, inputs := [15, 16] }],
    output := 17 }

theorem upper_mono : FanInTwo upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57561_aux

theorem PEqualNP.Outside.L_meta_57561 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491837 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_57561_aux.upperC, PEqualNP.Outside.L_meta_57561_aux.upper_mono, by decide, by decide +kernel⟩
