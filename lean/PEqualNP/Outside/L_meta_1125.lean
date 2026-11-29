import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1125_aux

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := ⟨[{ op := GateOp.and, inputs := [1, 2] }, { op := GateOp.or, inputs := [3, 5] }, { op := GateOp.or, inputs := [1, 2] }, { op := GateOp.or, inputs := [0, 8] }, { op := GateOp.and, inputs := [0, 8] }, { op := GateOp.or, inputs := [6, 10] }, { op := GateOp.or, inputs := [4, 11] }, { op := GateOp.or, inputs := [7, 12] }, { op := GateOp.and, inputs := [9, 13] }], 14⟩

theorem k1 : ∀ a b c d e f : Bool, c1.eval [a, b, c, d, e, f] = ((a && b) || (a && c) || (a && d) || (a && e) || (a && f) || (b && c) || (b && d) || (b && e) || (b && f) || (c && d) || (c && e) || (c && f)) := by
  decide

end PEqualNP.Outside.L_meta_1125_aux

open PEqualNP.Outside.L_meta_1125_aux in
theorem PEqualNP.Outside.L_meta_1125 : ∀ x : Fin 6 → Bool, (⟨[{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9, 13] }], 14⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn x) = ((fun y : Fin 6 → Bool => (y 0 && y 1) || (y 0 && y 2) || (y 0 && y 3) || (y 0 && y 4) || (y 0 && y 5) || (y 1 && y 2) || (y 1 && y 3) || (y 1 && y 4) || (y 1 && y 5) || (y 2 && y 3) || (y 2 && y 4) || (y 2 && y 5)) x) := by
  intro x
  have h : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
    simp [List.ofFn_succ]
  rw [h]
  exact k1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
