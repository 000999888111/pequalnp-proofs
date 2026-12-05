import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_164671_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [2, 1] },
    { op := GateOp.and, inputs := [6, 4] },
    { op := GateOp.not, inputs := [7] },
    { op := GateOp.or, inputs := [8, 0] },
    { op := GateOp.and, inputs := [9, 5] }],
    output := 10 }

end PEqualNP.Outside.L_meta_164671_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_164671_aux

theorem PEqualNP.Outside.L_meta_164671 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12370262272184942592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
