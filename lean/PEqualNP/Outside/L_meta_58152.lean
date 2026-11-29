import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58152_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def upperC : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 2] }, { op := GateOp.or, inputs := [0, 4] }, { op := GateOp.and, inputs := [1, 5] }, { op := GateOp.or, inputs := [1, 5] }, { op := GateOp.or, inputs := [3, 6] }, { op := GateOp.or, inputs := [7, 8] }, { op := GateOp.or, inputs := [4, 9] }, { op := GateOp.and, inputs := [10, 11] }, { op := GateOp.or, inputs := [0, 13] }, { op := GateOp.or, inputs := [12, 13] }, { op := GateOp.and, inputs := [12, 14] }, { op := GateOp.not, inputs := [15] }, { op := GateOp.or, inputs := [16, 17] }],
    output := 18 }

theorem upper_mono : FanInTwo upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58152_aux

theorem PEqualNP.Outside.L_meta_58152 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409267 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58152_aux.upperC, PEqualNP.Outside.L_meta_58152_aux.upper_mono, by decide, by decide +kernel⟩
