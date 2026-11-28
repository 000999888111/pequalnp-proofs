import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58388

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [3, 2] },
      { op := GateOp.or, inputs := [1, 4] },
      { op := GateOp.or, inputs := [6, 7] },
      { op := GateOp.or, inputs := [8, 5] },
      { op := GateOp.or, inputs := [8, 3] },
      { op := GateOp.and, inputs := [7, 5] },
      { op := GateOp.not, inputs := [5] },
      { op := GateOp.not, inputs := [9] },
      { op := GateOp.or, inputs := [0, 13] },
      { op := GateOp.or, inputs := [2, 10] },
      { op := GateOp.and, inputs := [1, 4] },
      { op := GateOp.and, inputs := [14, 15] },
      { op := GateOp.or, inputs := [1, 15] },
      { op := GateOp.or, inputs := [17, 16] }],
    output := 19 }

theorem fan : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ev : ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114590 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58388

theorem PEqualNP.Outside.L_meta_58388 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114590 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58388.C, PEqualNP.Outside.L_meta_58388.fan, by decide, PEqualNP.Outside.L_meta_58388.ev⟩
