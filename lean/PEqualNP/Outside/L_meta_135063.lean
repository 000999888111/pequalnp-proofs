import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135063_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.and, [13, 5]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135063_aux

theorem PEqualNP.Outside.L_meta_135063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3743879853562414148 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135063_aux.witness (by decide +kernel)
