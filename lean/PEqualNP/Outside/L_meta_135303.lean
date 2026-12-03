import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135303_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135303_aux

theorem PEqualNP.Outside.L_meta_135303 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838129933926797064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135303_aux.witness (by decide +kernel)
