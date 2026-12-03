import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135599_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135599_aux

theorem PEqualNP.Outside.L_meta_135599 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6182318588935538444 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135599_aux.witness (by decide +kernel)
