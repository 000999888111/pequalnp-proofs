import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_165850_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 4] },
    { op := GateOp.not, inputs := [6] },
    { op := GateOp.and, inputs := [7, 5] },
    { op := GateOp.or, inputs := [3, 8] },
    { op := GateOp.and, inputs := [9, 1] }],
    output := 10 }

end PEqualNP.Outside.L_meta_165850_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_165850_aux

theorem PEqualNP.Outside.L_meta_165850 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973779589745664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
