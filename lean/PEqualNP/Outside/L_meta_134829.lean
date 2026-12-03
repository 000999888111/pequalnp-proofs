import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134829_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134829_aux

theorem PEqualNP.Outside.L_meta_134829 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756325661786898181 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134829_aux.witness (by decide +kernel)
