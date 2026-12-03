import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135121_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135121_aux

theorem PEqualNP.Outside.L_meta_135121 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6848288426937740970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135121_aux.witness (by decide +kernel)
