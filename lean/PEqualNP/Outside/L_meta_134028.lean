import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134028_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134028_aux

theorem PEqualNP.Outside.L_meta_134028 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374216240831724547 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134028_aux.witness (by decide +kernel)
