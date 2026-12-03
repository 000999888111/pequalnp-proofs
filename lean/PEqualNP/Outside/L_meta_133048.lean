import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133048_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [5, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133048_aux

theorem PEqualNP.Outside.L_meta_133048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375530921450751047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133048_aux.witness (by decide +kernel)
