import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132372_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132372_aux

theorem PEqualNP.Outside.L_meta_132372 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086315984238444551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132372_aux.witness (by decide +kernel)
