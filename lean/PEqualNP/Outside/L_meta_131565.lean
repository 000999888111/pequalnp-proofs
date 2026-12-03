import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131565_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131565_aux

theorem PEqualNP.Outside.L_meta_131565 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17428949253141500175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131565_aux.witness (by decide +kernel)
