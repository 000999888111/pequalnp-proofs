import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132030_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132030_aux

theorem PEqualNP.Outside.L_meta_132030 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3874544308736771268 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132030_aux.witness (by decide +kernel)
