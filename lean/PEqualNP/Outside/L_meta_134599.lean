import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134599_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134599_aux

theorem PEqualNP.Outside.L_meta_134599 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14704196340063076522 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134599_aux.witness (by decide +kernel)
