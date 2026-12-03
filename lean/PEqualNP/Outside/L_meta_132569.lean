import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132569_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.or, [15, 14]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132569_aux

theorem PEqualNP.Outside.L_meta_132569 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15929754270278351667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132569_aux.witness (by decide +kernel)
