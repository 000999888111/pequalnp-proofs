import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59009_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def upperC : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [3, 4] }, { op := GateOp.and, inputs := [1, 5] }, { op := GateOp.or, inputs := [5, 6] }, { op := GateOp.or, inputs := [1, 8] }, { op := GateOp.or, inputs := [7, 9] }, { op := GateOp.or, inputs := [3, 10] }, { op := GateOp.or, inputs := [2, 11] }, { op := GateOp.and, inputs := [7, 11] }, { op := GateOp.and, inputs := [9, 11] }, { op := GateOp.and, inputs := [0, 12] }, { op := GateOp.or, inputs := [0, 14] }, { op := GateOp.not, inputs := [16] }, { op := GateOp.or, inputs := [7, 17] }, { op := GateOp.or, inputs := [15, 18] }, { op := GateOp.or, inputs := [13, 19] }],
    output := 20 }

theorem upper_mono : FanInTwo upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_59009_aux

theorem PEqualNP.Outside.L_meta_59009 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649390 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_59009_aux.upperC, PEqualNP.Outside.L_meta_59009_aux.upper_mono, by decide, by decide +kernel⟩
