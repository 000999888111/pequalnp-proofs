import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133142_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133142_aux

theorem PEqualNP.Outside.L_meta_133142 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3692801607671178860 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133142_aux.witness (by decide +kernel)
