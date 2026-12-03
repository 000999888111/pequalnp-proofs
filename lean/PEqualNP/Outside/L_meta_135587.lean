import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135587_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135587_aux

theorem PEqualNP.Outside.L_meta_135587 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17462702054741311488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135587_aux.witness (by decide +kernel)
