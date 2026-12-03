import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134408_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134408_aux

theorem PEqualNP.Outside.L_meta_134408 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413248255187202995 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134408_aux.witness (by decide +kernel)
