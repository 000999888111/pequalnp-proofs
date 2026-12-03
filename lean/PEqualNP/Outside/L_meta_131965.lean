import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131965_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.or, [15, 6]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_131965_aux

theorem PEqualNP.Outside.L_meta_131965 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250066946397629128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131965_aux.witness (by decide +kernel)
