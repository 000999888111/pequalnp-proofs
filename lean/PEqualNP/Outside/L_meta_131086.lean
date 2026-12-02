import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131086

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.and, [1, 3]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131086

theorem PEqualNP.Outside.L_meta_131086 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3723065859647405228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_131086.wit (by decide +kernel)
