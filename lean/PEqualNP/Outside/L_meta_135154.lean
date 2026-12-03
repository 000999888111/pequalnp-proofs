import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135154_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135154_aux

theorem PEqualNP.Outside.L_meta_135154 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083810232565528320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135154_aux.witness (by decide +kernel)
