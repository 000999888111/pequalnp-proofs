import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58475_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def upperC : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 2] }, { op := GateOp.or, inputs := [3, 6] }, { op := GateOp.or, inputs := [4, 6] }, { op := GateOp.and, inputs := [3, 7] }, { op := GateOp.or, inputs := [1, 9] }, { op := GateOp.or, inputs := [2, 9] }, { op := GateOp.and, inputs := [8, 10] }, { op := GateOp.or, inputs := [5, 12] }, { op := GateOp.or, inputs := [7, 12] }, { op := GateOp.and, inputs := [8, 12] }, { op := GateOp.and, inputs := [11, 13] }, { op := GateOp.or, inputs := [14, 15] }, { op := GateOp.not, inputs := [16] }, { op := GateOp.and, inputs := [17, 18] }],
    output := 19 }

theorem upper_mono : FanInTwo upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58475_aux

theorem PEqualNP.Outside.L_meta_58475 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180663 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58475_aux.upperC, PEqualNP.Outside.L_meta_58475_aux.upper_mono, by decide, by decide +kernel⟩
