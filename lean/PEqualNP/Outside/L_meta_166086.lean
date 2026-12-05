import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_166086_aux

def Cw : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [2, 4] },
    { op := GateOp.or, inputs := [6, 0] },
    { op := GateOp.and, inputs := [1, 2] },
    { op := GateOp.not, inputs := [8] },
    { op := GateOp.and, inputs := [9, 7] }],
    output := 10 }

end PEqualNP.Outside.L_meta_166086_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_166086_aux

theorem PEqualNP.Outside.L_meta_166086 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4195712363702921770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨Cw, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Cw]
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size, Cw]
  · decide +kernel
