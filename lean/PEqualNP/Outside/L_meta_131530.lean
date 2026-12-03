import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131530_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131530_aux

theorem PEqualNP.Outside.L_meta_131530 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771753984045027188 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131530_aux.witness (by decide +kernel)
