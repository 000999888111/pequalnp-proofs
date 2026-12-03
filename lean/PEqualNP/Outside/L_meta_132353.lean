import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132353_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132353_aux

theorem PEqualNP.Outside.L_meta_132353 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3707925329071700216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132353_aux.witness (by decide +kernel)
