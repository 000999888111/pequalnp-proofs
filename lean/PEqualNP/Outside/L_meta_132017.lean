import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132017_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132017_aux

theorem PEqualNP.Outside.L_meta_132017 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (935900983423729128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132017_aux.witness (by decide +kernel)
