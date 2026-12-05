import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_164680_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [5, 4] },
    { op := GateOp.or, inputs := [4, 5] },
    { op := GateOp.or, inputs := [7, 6] },
    { op := GateOp.and, inputs := [5, 1] },
    { op := GateOp.not, inputs := [8] },
    { op := GateOp.or, inputs := [9, 10] },
    { op := GateOp.and, inputs := [11, 2] }],
    output := 12 }

end PEqualNP.Outside.L_meta_164680_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_164680_aux

theorem PEqualNP.Outside.L_meta_164680 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313181676925168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
