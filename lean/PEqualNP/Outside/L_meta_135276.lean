import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135276_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135276_aux

theorem PEqualNP.Outside.L_meta_135276 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908714040159092157 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135276_aux.witness (by decide +kernel)
