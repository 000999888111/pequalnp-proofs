import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132211_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132211_aux

theorem PEqualNP.Outside.L_meta_132211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11579880213865037040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132211_aux.witness (by decide +kernel)
