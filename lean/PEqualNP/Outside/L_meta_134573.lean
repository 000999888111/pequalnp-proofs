import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134573_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134573_aux

theorem PEqualNP.Outside.L_meta_134573 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1031585999499558912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134573_aux.witness (by decide +kernel)
