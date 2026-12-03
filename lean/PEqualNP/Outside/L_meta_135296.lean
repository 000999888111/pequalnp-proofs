import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135296_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135296_aux

theorem PEqualNP.Outside.L_meta_135296 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7848767685602836608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135296_aux.witness (by decide +kernel)
