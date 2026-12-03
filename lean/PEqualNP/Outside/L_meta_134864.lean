import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134864_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134864_aux

theorem PEqualNP.Outside.L_meta_134864 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940361208385275655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134864_aux.witness (by decide +kernel)
