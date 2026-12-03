import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131879_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131879_aux

theorem PEqualNP.Outside.L_meta_131879 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216784199922109002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131879_aux.witness (by decide +kernel)
