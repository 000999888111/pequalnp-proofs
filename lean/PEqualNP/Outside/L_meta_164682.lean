import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_164682_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [5, 2] },
    { op := GateOp.and, inputs := [6, 0] },
    { op := GateOp.or, inputs := [7, 2] },
    { op := GateOp.and, inputs := [3, 8] },
    { op := GateOp.and, inputs := [9, 4] },
    { op := GateOp.or, inputs := [10, 7] }],
    output := 11 }

end PEqualNP.Outside.L_meta_164682_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_164682_aux

theorem PEqualNP.Outside.L_meta_164682 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062436906681016480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
