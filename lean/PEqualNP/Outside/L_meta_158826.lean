import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_158826_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.not, inputs := [2] },
    { op := GateOp.and, inputs := [6, 1] },
    { op := GateOp.or, inputs := [4, 3] },
    { op := GateOp.or, inputs := [8, 7] },
    { op := GateOp.or, inputs := [9, 8] },
    { op := GateOp.or, inputs := [10, 0] }],
    output := 11 }

end PEqualNP.Outside.L_meta_158826_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_158826_aux

theorem PEqualNP.Outside.L_meta_158826 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743725817200558 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
