import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132525_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132525_aux

theorem PEqualNP.Outside.L_meta_132525 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17506092379858971340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132525_aux.witness (by decide +kernel)
