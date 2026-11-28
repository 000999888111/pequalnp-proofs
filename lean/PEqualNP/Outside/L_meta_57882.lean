import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57882_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def upperC : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 1] }, { op := GateOp.and, inputs := [2, 4] }, { op := GateOp.or, inputs := [6, 7] }, { op := GateOp.or, inputs := [2, 8] }, { op := GateOp.or, inputs := [3, 8] }, { op := GateOp.or, inputs := [4, 9] }, { op := GateOp.and, inputs := [3, 11] }, { op := GateOp.or, inputs := [0, 12] }, { op := GateOp.and, inputs := [1, 13] }, { op := GateOp.or, inputs := [12, 14] }, { op := GateOp.or, inputs := [5, 15] }, { op := GateOp.not, inputs := [16] }, { op := GateOp.and, inputs := [10, 17] }],
    output := 18 }

theorem upper_mono : FanInTwo upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57882_aux

theorem PEqualNP.Outside.L_meta_57882 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164117 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_57882_aux.upperC, PEqualNP.Outside.L_meta_57882_aux.upper_mono, by decide, by decide +kernel⟩
