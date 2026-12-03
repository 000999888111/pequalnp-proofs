import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133160_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [3, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133160_aux

theorem PEqualNP.Outside.L_meta_133160 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14983704387280817732 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133160_aux.witness (by decide +kernel)
