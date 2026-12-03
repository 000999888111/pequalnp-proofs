import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131736_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131736_aux

theorem PEqualNP.Outside.L_meta_131736 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1962349711381744844 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131736_aux.witness (by decide +kernel)
