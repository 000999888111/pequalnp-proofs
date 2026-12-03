import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133414_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133414_aux

theorem PEqualNP.Outside.L_meta_133414 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12590937262570208441 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133414_aux.witness (by decide +kernel)
