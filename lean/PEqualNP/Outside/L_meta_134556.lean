import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134556_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134556_aux

theorem PEqualNP.Outside.L_meta_134556 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081092387192753288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134556_aux.witness (by decide +kernel)
