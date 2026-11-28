import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59203

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [2, 1] },
      { op := GateOp.and, inputs := [4, 3] },
      { op := GateOp.or, inputs := [3, 5] },
      { op := GateOp.or, inputs := [7, 5] },
      { op := GateOp.not, inputs := [2] },
      { op := GateOp.not, inputs := [3] },
      { op := GateOp.or, inputs := [8, 1] },
      { op := GateOp.or, inputs := [9, 6] },
      { op := GateOp.not, inputs := [13] },
      { op := GateOp.and, inputs := [8, 6] },
      { op := GateOp.or, inputs := [15, 0] },
      { op := GateOp.or, inputs := [16, 2] },
      { op := GateOp.not, inputs := [14] },
      { op := GateOp.and, inputs := [12, 17] },
      { op := GateOp.not, inputs := [12] },
      { op := GateOp.or, inputs := [14, 19] }],
    output := 21 }

theorem fan : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ev : ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699323 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_59203

theorem PEqualNP.Outside.L_meta_59203 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699323 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_59203.C, PEqualNP.Outside.L_meta_59203.fan, by decide, PEqualNP.Outside.L_meta_59203.ev⟩
