import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132210_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132210_aux

theorem PEqualNP.Outside.L_meta_132210 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10344637296027863280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132210_aux.witness (by decide +kernel)
