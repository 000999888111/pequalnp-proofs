import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132406_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 11]⟩,
    ⟨.or, [17, 10]⟩], 18⟩

end PEqualNP.Outside.L_meta_132406_aux

theorem PEqualNP.Outside.L_meta_132406 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11601271534700067488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132406_aux.witness (by decide +kernel)
