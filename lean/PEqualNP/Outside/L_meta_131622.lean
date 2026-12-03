import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131622_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131622_aux

theorem PEqualNP.Outside.L_meta_131622 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1137175985109139336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131622_aux.witness (by decide +kernel)
