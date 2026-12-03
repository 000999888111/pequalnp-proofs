import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131581_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131581_aux

theorem PEqualNP.Outside.L_meta_131581 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398798779724005975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131581_aux.witness (by decide +kernel)
