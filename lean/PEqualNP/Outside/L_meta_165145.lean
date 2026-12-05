import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_165145_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [3, 5] },
    { op := GateOp.and, inputs := [0, 1] },
    { op := GateOp.not, inputs := [7] },
    { op := GateOp.not, inputs := [8] },
    { op := GateOp.not, inputs := [4] },
    { op := GateOp.or, inputs := [6, 10] },
    { op := GateOp.and, inputs := [9, 11] }],
    output := 12 }

end PEqualNP.Outside.L_meta_165145_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_165145_aux

theorem PEqualNP.Outside.L_meta_165145 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799982906855164040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
