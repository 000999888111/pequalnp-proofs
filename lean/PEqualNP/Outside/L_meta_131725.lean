import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131725_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131725_aux

theorem PEqualNP.Outside.L_meta_131725 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11068159033965932800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131725_aux.witness (by decide +kernel)
