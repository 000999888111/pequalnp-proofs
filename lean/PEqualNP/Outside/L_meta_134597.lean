import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134597_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134597_aux

theorem PEqualNP.Outside.L_meta_134597 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17437920092280000785 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134597_aux.witness (by decide +kernel)
