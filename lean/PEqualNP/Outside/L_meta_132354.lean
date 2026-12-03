import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132354_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [8, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132354_aux

theorem PEqualNP.Outside.L_meta_132354 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16339246368429149967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132354_aux.witness (by decide +kernel)
