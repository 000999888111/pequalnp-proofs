import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_164711_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.not, inputs := [5] },
    { op := GateOp.or, inputs := [2, 1] },
    { op := GateOp.or, inputs := [6, 7] },
    { op := GateOp.not, inputs := [8] },
    { op := GateOp.or, inputs := [9, 0] },
    { op := GateOp.and, inputs := [10, 4] },
    { op := GateOp.or, inputs := [11, 6] }],
    output := 12 }

end PEqualNP.Outside.L_meta_164711_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_164711_aux

theorem PEqualNP.Outside.L_meta_164711 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12369980805798166527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
