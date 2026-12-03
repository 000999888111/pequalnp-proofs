import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134802_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [17, 12]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134802_aux

theorem PEqualNP.Outside.L_meta_134802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (580331327587156036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134802_aux.witness (by decide +kernel)
