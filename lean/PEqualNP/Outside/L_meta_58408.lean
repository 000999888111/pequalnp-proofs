import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58408_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def upperC : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 2] }, { op := GateOp.or, inputs := [4, 5] }, { op := GateOp.or, inputs := [6, 7] }, { op := GateOp.and, inputs := [0, 8] }, { op := GateOp.and, inputs := [3, 8] }, { op := GateOp.or, inputs := [1, 9] }, { op := GateOp.or, inputs := [9, 10] }, { op := GateOp.and, inputs := [4, 11] }, { op := GateOp.or, inputs := [5, 12] }, { op := GateOp.or, inputs := [4, 14] }, { op := GateOp.or, inputs := [0, 15] }, { op := GateOp.not, inputs := [16] }, { op := GateOp.or, inputs := [9, 17] }, { op := GateOp.or, inputs := [13, 18] }],
    output := 19 }

theorem upper_mono : FanInTwo upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58408_aux

theorem PEqualNP.Outside.L_meta_58408 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114998 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58408_aux.upperC, PEqualNP.Outside.L_meta_58408_aux.upper_mono, by decide, by decide +kernel⟩
