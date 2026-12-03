import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134074_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134074_aux

theorem PEqualNP.Outside.L_meta_134074 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9098518389571240128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134074_aux.witness (by decide +kernel)
