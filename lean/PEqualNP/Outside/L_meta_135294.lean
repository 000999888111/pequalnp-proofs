import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135294_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135294_aux

theorem PEqualNP.Outside.L_meta_135294 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872455061077284976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135294_aux.witness (by decide +kernel)
