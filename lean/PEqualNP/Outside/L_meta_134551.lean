import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134551_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134551_aux

theorem PEqualNP.Outside.L_meta_134551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8964428291019164808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134551_aux.witness (by decide +kernel)
