import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135062_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135062_aux

theorem PEqualNP.Outside.L_meta_135062 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10150269504478572772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135062_aux.witness (by decide +kernel)
