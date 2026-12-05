import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_165305_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [1, 0] },
    { op := GateOp.not, inputs := [6] },
    { op := GateOp.and, inputs := [7, 4] },
    { op := GateOp.or, inputs := [8, 6] },
    { op := GateOp.or, inputs := [8, 3] },
    { op := GateOp.and, inputs := [9, 10] },
    { op := GateOp.not, inputs := [11] }],
    output := 12 }

end PEqualNP.Outside.L_meta_165305_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_165305_aux

theorem PEqualNP.Outside.L_meta_165305 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (38412533941958655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
