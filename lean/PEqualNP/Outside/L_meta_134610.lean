import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134610_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134610_aux

theorem PEqualNP.Outside.L_meta_134610 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15876592749357693952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134610_aux.witness (by decide +kernel)
