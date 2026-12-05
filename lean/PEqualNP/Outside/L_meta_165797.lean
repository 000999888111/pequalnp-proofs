import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_165797_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [3, 0] },
    { op := GateOp.or, inputs := [6, 5] },
    { op := GateOp.not, inputs := [7] },
    { op := GateOp.or, inputs := [8, 1] },
    { op := GateOp.or, inputs := [9, 2] }],
    output := 10 }

end PEqualNP.Outside.L_meta_165797_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_165797_aux

theorem PEqualNP.Outside.L_meta_165797 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723555212295679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
