import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131802_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [15, 5]⟩,
    ⟨.or, [16, 14]⟩,
    ⟨.and, [17, 13]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_131802_aux

theorem PEqualNP.Outside.L_meta_131802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11590471406315896832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131802_aux.witness (by decide +kernel)
