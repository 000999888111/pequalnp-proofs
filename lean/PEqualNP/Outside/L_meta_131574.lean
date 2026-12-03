import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131574_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131574_aux

theorem PEqualNP.Outside.L_meta_131574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5979357537683251712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131574_aux.witness (by decide +kernel)
