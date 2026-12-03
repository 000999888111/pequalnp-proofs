import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134635_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134635_aux

theorem PEqualNP.Outside.L_meta_134635 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4340623404149038536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134635_aux.witness (by decide +kernel)
