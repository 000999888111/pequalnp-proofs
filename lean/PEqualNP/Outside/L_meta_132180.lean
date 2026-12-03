import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132180_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [13, 5]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132180_aux

theorem PEqualNP.Outside.L_meta_132180 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3381676586148962464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132180_aux.witness (by decide +kernel)
