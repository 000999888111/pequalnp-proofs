import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134461_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134461_aux

theorem PEqualNP.Outside.L_meta_134461 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17867462834485852872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134461_aux.witness (by decide +kernel)
