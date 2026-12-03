import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132193_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132193_aux

theorem PEqualNP.Outside.L_meta_132193 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15986896717943148823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132193_aux.witness (by decide +kernel)
