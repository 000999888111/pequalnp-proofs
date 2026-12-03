import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134084_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134084_aux

theorem PEqualNP.Outside.L_meta_134084 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3486064202131491840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134084_aux.witness (by decide +kernel)
