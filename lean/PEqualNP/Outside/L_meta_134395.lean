import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134395_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [12, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134395_aux

theorem PEqualNP.Outside.L_meta_134395 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217055831634258088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134395_aux.witness (by decide +kernel)
