import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135207_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135207_aux

theorem PEqualNP.Outside.L_meta_135207 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13895235211606493774 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135207_aux.witness (by decide +kernel)
