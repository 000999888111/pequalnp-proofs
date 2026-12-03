import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131670_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [8, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131670_aux

theorem PEqualNP.Outside.L_meta_131670 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17867740108077068014 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131670_aux.witness (by decide +kernel)
