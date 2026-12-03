import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135634_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 10]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135634_aux

theorem PEqualNP.Outside.L_meta_135634 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746719149628850176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135634_aux.witness (by decide +kernel)
