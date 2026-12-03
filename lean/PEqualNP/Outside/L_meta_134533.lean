import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134533_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134533_aux

theorem PEqualNP.Outside.L_meta_134533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157312738597024725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134533_aux.witness (by decide +kernel)
