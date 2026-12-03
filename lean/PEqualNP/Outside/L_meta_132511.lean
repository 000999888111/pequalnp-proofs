import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132511_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132511_aux

theorem PEqualNP.Outside.L_meta_132511 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16206485395123837337 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132511_aux.witness (by decide +kernel)
