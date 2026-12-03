import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135210_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135210_aux

theorem PEqualNP.Outside.L_meta_135210 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223513871959952910 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135210_aux.witness (by decide +kernel)
