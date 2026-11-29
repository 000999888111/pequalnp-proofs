import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57587

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 2] },
      { op := GateOp.and, inputs := [6, 3] },
      { op := GateOp.or, inputs := [4, 7] },
      { op := GateOp.or, inputs := [6, 5] },
      { op := GateOp.or, inputs := [5, 0] },
      { op := GateOp.or, inputs := [9, 3] },
      { op := GateOp.not, inputs := [10] },
      { op := GateOp.and, inputs := [11, 0] },
      { op := GateOp.and, inputs := [8, 11] },
      { op := GateOp.or, inputs := [13, 12] },
      { op := GateOp.not, inputs := [14] },
      { op := GateOp.and, inputs := [15, 16] }],
    output := 17 }

theorem fan : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ev : ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549422 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57587

theorem PEqualNP.Outside.L_meta_57587 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549422 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_57587.C, PEqualNP.Outside.L_meta_57587.fan, by decide, PEqualNP.Outside.L_meta_57587.ev⟩
