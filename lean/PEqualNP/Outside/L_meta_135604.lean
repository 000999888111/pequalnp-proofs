import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135604_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135604_aux

theorem PEqualNP.Outside.L_meta_135604 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158769132147855697 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135604_aux.witness (by decide +kernel)
