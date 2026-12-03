import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131720_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131720_aux

theorem PEqualNP.Outside.L_meta_131720 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17198064851604327645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131720_aux.witness (by decide +kernel)
