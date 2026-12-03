import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131703_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_131703_aux

theorem PEqualNP.Outside.L_meta_131703 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360011773710616776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131703_aux.witness (by decide +kernel)
