import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133038_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133038_aux

theorem PEqualNP.Outside.L_meta_133038 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192149244013486240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133038_aux.witness (by decide +kernel)
