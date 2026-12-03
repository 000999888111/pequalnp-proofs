import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135227_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135227_aux

theorem PEqualNP.Outside.L_meta_135227 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16141148377471123470 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135227_aux.witness (by decide +kernel)
