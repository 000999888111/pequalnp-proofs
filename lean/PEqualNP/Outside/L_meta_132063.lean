import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132063_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [14, 5]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132063_aux

theorem PEqualNP.Outside.L_meta_132063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16318549673239349452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132063_aux.witness (by decide +kernel)
