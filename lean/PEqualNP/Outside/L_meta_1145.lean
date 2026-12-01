import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1145

private theorem ofFn6 (x : Fin 6 → Bool) :
    List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
  simp [List.ofFn_succ]

private theorem k1 : ∀ a b c d e f : Bool, (⟨[{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 18] }], 19⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval [a, b, c, d, e, f] = ((a && b) || (a && c) || (a && d) || (a && e) || (a && f) || (b && c) || (b && d) || (b && e) || (b && f) || (c && d) || (c && e) || (c && f) || (d && e) || (d && f) || (e && f)) := by
  decide +kernel

end PEqualNP.Outside.L_meta_1145

theorem PEqualNP.Outside.L_meta_1145 : ∀ x : Fin 6 → Bool, (⟨[{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 18] }], 19⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn x) = ((fun y : Fin 6 → Bool => (y 0 && y 1) || (y 0 && y 2) || (y 0 && y 3) || (y 0 && y 4) || (y 0 && y 5) || (y 1 && y 2) || (y 1 && y 3) || (y 1 && y 4) || (y 1 && y 5) || (y 2 && y 3) || (y 2 && y 4) || (y 2 && y 5) || (y 3 && y 4) || (y 3 && y 5) || (y 4 && y 5)) x) := by
  intro x
  rw [PEqualNP.Outside.L_meta_1145.ofFn6 x]
  exact PEqualNP.Outside.L_meta_1145.k1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
