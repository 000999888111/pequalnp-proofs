import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134595_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134595_aux

theorem PEqualNP.Outside.L_meta_134595 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14722495192241983472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134595_aux.witness (by decide +kernel)
