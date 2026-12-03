import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135508_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135508_aux

theorem PEqualNP.Outside.L_meta_135508 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8645836980036103404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135508_aux.witness (by decide +kernel)
