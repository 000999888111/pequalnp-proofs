import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133427_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133427_aux

theorem PEqualNP.Outside.L_meta_133427 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6876433829933525504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133427_aux.witness (by decide +kernel)
