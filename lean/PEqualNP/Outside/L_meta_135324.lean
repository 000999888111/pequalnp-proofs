import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135324_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135324_aux

theorem PEqualNP.Outside.L_meta_135324 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1238505345369811456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135324_aux.witness (by decide +kernel)
