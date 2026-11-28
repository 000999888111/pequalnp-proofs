import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57458_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def upperC : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 1] }, { op := GateOp.or, inputs := [2, 6] }, { op := GateOp.or, inputs := [3, 6] }, { op := GateOp.and, inputs := [5, 7] }, { op := GateOp.or, inputs := [1, 9] }, { op := GateOp.or, inputs := [4, 9] }, { op := GateOp.or, inputs := [7, 9] }, { op := GateOp.not, inputs := [10] }, { op := GateOp.and, inputs := [8, 11] }, { op := GateOp.or, inputs := [3, 13] }, { op := GateOp.and, inputs := [12, 15] }, { op := GateOp.or, inputs := [14, 16] }],
    output := 17 }

theorem upper_mono : FanInTwo upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57458_aux

theorem PEqualNP.Outside.L_meta_57458 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4312637 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_57458_aux.upperC, PEqualNP.Outside.L_meta_57458_aux.upper_mono, by decide, by decide +kernel⟩
