import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135609_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 13]⟩], 16⟩

end PEqualNP.Outside.L_meta_135609_aux

theorem PEqualNP.Outside.L_meta_135609 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13564222906312228949 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135609_aux.witness (by decide +kernel)
