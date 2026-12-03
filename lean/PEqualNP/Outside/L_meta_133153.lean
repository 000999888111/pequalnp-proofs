import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133153_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [13, 0]⟩,
    ⟨.and, [2, 16]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133153_aux

theorem PEqualNP.Outside.L_meta_133153 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14828662222355542449 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133153_aux.witness (by decide +kernel)
