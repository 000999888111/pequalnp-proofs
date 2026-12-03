import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135497_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135497_aux

theorem PEqualNP.Outside.L_meta_135497 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213020506689948919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135497_aux.witness (by decide +kernel)
