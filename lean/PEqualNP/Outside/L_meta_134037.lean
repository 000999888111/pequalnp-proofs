import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134037_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [7, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134037_aux

theorem PEqualNP.Outside.L_meta_134037 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18342314712990023420 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134037_aux.witness (by decide +kernel)
