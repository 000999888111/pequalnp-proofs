import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_166024_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 2] },
    { op := GateOp.or, inputs := [6, 5] },
    { op := GateOp.not, inputs := [3] },
    { op := GateOp.or, inputs := [8, 0] },
    { op := GateOp.not, inputs := [5] },
    { op := GateOp.and, inputs := [7, 9] },
    { op := GateOp.and, inputs := [10, 11] }],
    output := 12 }

end PEqualNP.Outside.L_meta_166024_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_166024_aux

theorem PEqualNP.Outside.L_meta_166024 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2835130620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
