import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131850_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [16, 14]⟩,
    ⟨.or, [17, 11]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_131850_aux

theorem PEqualNP.Outside.L_meta_131850 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838267921203367036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131850_aux.witness (by decide +kernel)
