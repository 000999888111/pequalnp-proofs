import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135566_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135566_aux

theorem PEqualNP.Outside.L_meta_135566 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1412741121734389904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135566_aux.witness (by decide +kernel)
