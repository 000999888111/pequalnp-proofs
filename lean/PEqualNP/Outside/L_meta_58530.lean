import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58530_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def upperC : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 3] }, { op := GateOp.and, inputs := [2, 4] }, { op := GateOp.or, inputs := [4, 5] }, { op := GateOp.and, inputs := [2, 6] }, { op := GateOp.or, inputs := [2, 6] }, { op := GateOp.and, inputs := [0, 8] }, { op := GateOp.and, inputs := [1, 8] }, { op := GateOp.and, inputs := [7, 8] }, { op := GateOp.or, inputs := [8, 9] }, { op := GateOp.or, inputs := [12, 13] }, { op := GateOp.not, inputs := [14] }, { op := GateOp.or, inputs := [15, 16] }, { op := GateOp.and, inputs := [10, 17] }, { op := GateOp.or, inputs := [11, 18] }],
    output := 19 }

theorem upper_mono : FanInTwo upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58530_aux

theorem PEqualNP.Outside.L_meta_58530 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182846 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58530_aux.upperC, PEqualNP.Outside.L_meta_58530_aux.upper_mono, by decide, by decide +kernel⟩
