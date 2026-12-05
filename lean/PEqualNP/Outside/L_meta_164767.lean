import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_164767_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.not, inputs := [5] },
    { op := GateOp.or, inputs := [6, 3] },
    { op := GateOp.not, inputs := [0] },
    { op := GateOp.and, inputs := [8, 7] },
    { op := GateOp.and, inputs := [9, 2] }],
    output := 10 }

end PEqualNP.Outside.L_meta_164767_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_164767_aux

theorem PEqualNP.Outside.L_meta_164767 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764695485311897680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
