import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132461_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132461_aux

theorem PEqualNP.Outside.L_meta_132461 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557414417347915844 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132461_aux.witness (by decide +kernel)
