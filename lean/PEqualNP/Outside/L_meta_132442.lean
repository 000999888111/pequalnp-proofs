import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132442_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132442_aux

theorem PEqualNP.Outside.L_meta_132442 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3529757776860160746 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132442_aux.witness (by decide +kernel)
