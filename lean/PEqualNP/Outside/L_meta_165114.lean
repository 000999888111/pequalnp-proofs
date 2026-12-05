import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_165114_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [3, 5] },
    { op := GateOp.and, inputs := [4, 6] },
    { op := GateOp.not, inputs := [1] },
    { op := GateOp.or, inputs := [8, 7] },
    { op := GateOp.and, inputs := [9, 2] },
    { op := GateOp.not, inputs := [10] }],
    output := 11 }

end PEqualNP.Outside.L_meta_165114_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_165114_aux

theorem PEqualNP.Outside.L_meta_165114 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1139357722199707599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
