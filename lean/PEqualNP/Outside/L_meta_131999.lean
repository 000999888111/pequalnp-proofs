import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131999_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_131999_aux

theorem PEqualNP.Outside.L_meta_131999 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11562861199786803440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131999_aux.witness (by decide +kernel)
