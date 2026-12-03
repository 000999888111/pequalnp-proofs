import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134211_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [11, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134211_aux

theorem PEqualNP.Outside.L_meta_134211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441677674449428319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134211_aux.witness (by decide +kernel)
