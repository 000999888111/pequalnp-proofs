import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135255_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135255_aux

theorem PEqualNP.Outside.L_meta_135255 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12294826986445165841 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135255_aux.witness (by decide +kernel)
