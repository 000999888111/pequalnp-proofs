import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1111

private theorem ofFn6 (x : Fin 6 → Bool) :
    List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
  simp [List.ofFn_succ]

private theorem k1 : ∀ a b c d e f : Bool, (⟨[{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 10] }], 11⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval [a, b, c, d, e, f] = ((a && c) || (a && d) || (a && f) || (b && c) || (b && d) || (b && e)) := by
  decide +kernel

end PEqualNP.Outside.L_meta_1111

theorem PEqualNP.Outside.L_meta_1111 : ∀ x : Fin 6 → Bool, (⟨[{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 10] }], 11⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn x) = ((fun y : Fin 6 → Bool => (y 0 && y 2) || (y 0 && y 3) || (y 0 && y 5) || (y 1 && y 2) || (y 1 && y 3) || (y 1 && y 4)) x) := by
  intro x
  rw [PEqualNP.Outside.L_meta_1111.ofFn6 x]
  exact PEqualNP.Outside.L_meta_1111.k1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
