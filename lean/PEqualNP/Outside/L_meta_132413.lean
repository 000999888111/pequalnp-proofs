import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132413_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132413_aux

theorem PEqualNP.Outside.L_meta_132413 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13839492385644408558 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132413_aux.witness (by decide +kernel)
