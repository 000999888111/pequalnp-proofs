import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131690_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131690_aux

theorem PEqualNP.Outside.L_meta_131690 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374365493926222864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131690_aux.witness (by decide +kernel)
