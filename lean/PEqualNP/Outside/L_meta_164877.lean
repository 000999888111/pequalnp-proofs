import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_164877_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [4, 5] },
    { op := GateOp.and, inputs := [6, 2] },
    { op := GateOp.or, inputs := [7, 3] },
    { op := GateOp.not, inputs := [5] },
    { op := GateOp.and, inputs := [9, 6] },
    { op := GateOp.and, inputs := [8, 10] },
    { op := GateOp.or, inputs := [11, 7] }],
    output := 12 }

end PEqualNP.Outside.L_meta_164877_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_164877_aux

theorem PEqualNP.Outside.L_meta_164877 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481389998080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
