import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131787_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131787_aux

theorem PEqualNP.Outside.L_meta_131787 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441772013392498447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131787_aux.witness (by decide +kernel)
