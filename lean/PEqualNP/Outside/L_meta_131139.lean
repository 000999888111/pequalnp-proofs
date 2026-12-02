import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131139

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the inputs; each gate reads earlier wires. Found by a SAT search of our own. -/
def circ : Circuit :=
  ⟨[⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.not, [16]⟩,
    ⟨GateOp.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131139

open PEqualNP.Outside.L_meta_131139 in
theorem PEqualNP.Outside.L_meta_131139 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (30765370841856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine ⟨circ, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circ]
  · decide +kernel

