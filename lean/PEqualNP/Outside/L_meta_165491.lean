import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_165491_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.not, inputs := [5] },
    { op := GateOp.and, inputs := [6, 0] },
    { op := GateOp.or, inputs := [1, 7] },
    { op := GateOp.not, inputs := [8] },
    { op := GateOp.or, inputs := [9, 2] }],
    output := 10 }

end PEqualNP.Outside.L_meta_165491_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_165491_aux

theorem PEqualNP.Outside.L_meta_165491 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578661999618945521 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
