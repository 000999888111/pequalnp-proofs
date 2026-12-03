import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135107_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135107_aux

theorem PEqualNP.Outside.L_meta_135107 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17366425521193352204 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135107_aux.witness (by decide +kernel)
