import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132081_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132081_aux

theorem PEqualNP.Outside.L_meta_132081 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17653236207982878754 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132081_aux.witness (by decide +kernel)
