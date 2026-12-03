import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135293_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135293_aux

theorem PEqualNP.Outside.L_meta_135293 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4593883552930261738 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135293_aux.witness (by decide +kernel)
