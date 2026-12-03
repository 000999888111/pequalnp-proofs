import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133095_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133095_aux

theorem PEqualNP.Outside.L_meta_133095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16213488550140772846 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133095_aux.witness (by decide +kernel)
