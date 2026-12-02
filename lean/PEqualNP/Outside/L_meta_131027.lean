import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131027

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the inputs; each gate reads earlier wires. Found by a SAT search of our own. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.and, [8, 13]⟩,
    ⟨GateOp.and, [2, 12]⟩,
    ⟨GateOp.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131027

open PEqualNP.Outside.L_meta_131027 in
theorem PEqualNP.Outside.L_meta_131027 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18108225303926144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨circ, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circ]
  · decide +kernel

