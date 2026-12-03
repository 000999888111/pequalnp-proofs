import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132351_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132351_aux

theorem PEqualNP.Outside.L_meta_132351 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4677691897260161584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132351_aux.witness (by decide +kernel)
