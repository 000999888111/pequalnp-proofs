import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131817_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131817_aux

theorem PEqualNP.Outside.L_meta_131817 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764409373912712128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131817_aux.witness (by decide +kernel)
