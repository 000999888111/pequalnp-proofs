import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134304_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 6]⟩,
    ⟨.and, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134304_aux

theorem PEqualNP.Outside.L_meta_134304 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374873439598249994 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134304_aux.witness (by decide +kernel)
