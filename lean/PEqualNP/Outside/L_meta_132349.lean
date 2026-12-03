import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132349_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132349_aux

theorem PEqualNP.Outside.L_meta_132349 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974344582899193343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132349_aux.witness (by decide +kernel)
