import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134537_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134537_aux

theorem PEqualNP.Outside.L_meta_134537 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530225421225353 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134537_aux.witness (by decide +kernel)
