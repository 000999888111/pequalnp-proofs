import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135252_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135252_aux

theorem PEqualNP.Outside.L_meta_135252 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084954904976166657 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135252_aux.witness (by decide +kernel)
