import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132488_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132488_aux

theorem PEqualNP.Outside.L_meta_132488 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085041030614386807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132488_aux.witness (by decide +kernel)
