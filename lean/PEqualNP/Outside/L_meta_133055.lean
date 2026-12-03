import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133055_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.or, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133055_aux

theorem PEqualNP.Outside.L_meta_133055 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9868501686349420031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133055_aux.witness (by decide +kernel)
