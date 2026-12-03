import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131642_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131642_aux

theorem PEqualNP.Outside.L_meta_131642 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9169135399498469520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131642_aux.witness (by decide +kernel)
