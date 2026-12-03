import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134590_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134590_aux

theorem PEqualNP.Outside.L_meta_134590 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361607036250468268 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134590_aux.witness (by decide +kernel)
