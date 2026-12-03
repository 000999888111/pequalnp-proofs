import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131087

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.and, [0, 3]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131087

theorem PEqualNP.Outside.L_meta_131087 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3734023677278267904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_131087.wit (by decide +kernel)
