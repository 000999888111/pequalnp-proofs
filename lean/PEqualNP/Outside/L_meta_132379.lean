import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132379_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [1, 15]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132379_aux

theorem PEqualNP.Outside.L_meta_132379 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14704195668890591402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132379_aux.witness (by decide +kernel)
