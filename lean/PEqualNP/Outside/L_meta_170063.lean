import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_170063_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [3, 5] },
    { op := GateOp.or, inputs := [1, 6] },
    { op := GateOp.and, inputs := [7, 0] },
    { op := GateOp.or, inputs := [8, 4] },
    { op := GateOp.and, inputs := [2, 9] },
    { op := GateOp.or, inputs := [10, 6] },
    { op := GateOp.and, inputs := [11, 5] }],
    output := 12 }

end PEqualNP.Outside.L_meta_170063_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_170063_aux

theorem PEqualNP.Outside.L_meta_170063 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521399303077888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
