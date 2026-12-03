import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131533_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131533_aux

theorem PEqualNP.Outside.L_meta_131533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16195210289993479679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131533_aux.witness (by decide +kernel)
