import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131120_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131120_aux

theorem PEqualNP.Outside.L_meta_131120 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213301900921912241 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131120_aux.witness (by decide +kernel)
