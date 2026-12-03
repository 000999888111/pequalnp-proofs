import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133062_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [9, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133062_aux

theorem PEqualNP.Outside.L_meta_133062 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444591612190849752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133062_aux.witness (by decide +kernel)
