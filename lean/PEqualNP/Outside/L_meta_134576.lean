import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134576_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [7, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134576_aux

theorem PEqualNP.Outside.L_meta_134576 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082140537204292531 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134576_aux.witness (by decide +kernel)
