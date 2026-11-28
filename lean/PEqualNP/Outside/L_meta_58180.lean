import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58180_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def upperC : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 2] }, { op := GateOp.or, inputs := [4, 5] }, { op := GateOp.and, inputs := [0, 6] }, { op := GateOp.or, inputs := [0, 6] }, { op := GateOp.and, inputs := [0, 7] }, { op := GateOp.or, inputs := [2, 7] }, { op := GateOp.and, inputs := [7, 9] }, { op := GateOp.not, inputs := [11] }, { op := GateOp.or, inputs := [4, 13] }, { op := GateOp.or, inputs := [10, 14] }, { op := GateOp.and, inputs := [3, 15] }, { op := GateOp.or, inputs := [8, 16] }, { op := GateOp.or, inputs := [12, 17] }],
    output := 18 }

theorem upper_mono : FanInTwo upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58180_aux

theorem PEqualNP.Outside.L_meta_58180 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491710 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58180_aux.upperC, PEqualNP.Outside.L_meta_58180_aux.upper_mono, by decide, by decide +kernel⟩
