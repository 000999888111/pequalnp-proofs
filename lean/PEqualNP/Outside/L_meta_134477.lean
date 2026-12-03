import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134477_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134477_aux

theorem PEqualNP.Outside.L_meta_134477 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084831028555235157 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134477_aux.witness (by decide +kernel)
