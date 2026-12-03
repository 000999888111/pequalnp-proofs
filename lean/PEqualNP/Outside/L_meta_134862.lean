import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134862_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134862_aux

theorem PEqualNP.Outside.L_meta_134862 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216251139563997096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134862_aux.witness (by decide +kernel)
