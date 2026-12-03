import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135610_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135610_aux

theorem PEqualNP.Outside.L_meta_135610 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (400693426225409228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135610_aux.witness (by decide +kernel)
