import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134589_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134589_aux

theorem PEqualNP.Outside.L_meta_134589 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682048585701658128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134589_aux.witness (by decide +kernel)
