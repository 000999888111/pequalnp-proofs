import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132359_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 8]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132359_aux

theorem PEqualNP.Outside.L_meta_132359 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12392515703484841984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132359_aux.witness (by decide +kernel)
