import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135565_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135565_aux

theorem PEqualNP.Outside.L_meta_135565 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432294880102687621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135565_aux.witness (by decide +kernel)
