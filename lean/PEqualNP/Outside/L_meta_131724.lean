import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131724_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_131724_aux

theorem PEqualNP.Outside.L_meta_131724 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9185372882660292720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131724_aux.witness (by decide +kernel)
