import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134429_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [6, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134429_aux

theorem PEqualNP.Outside.L_meta_134429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3062175398356502728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134429_aux.witness (by decide +kernel)
