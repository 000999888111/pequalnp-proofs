import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133154_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [14, 5]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133154_aux

theorem PEqualNP.Outside.L_meta_133154 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12663848612888577285 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133154_aux.witness (by decide +kernel)
