import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132067_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132067_aux

theorem PEqualNP.Outside.L_meta_132067 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12970282241681752847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132067_aux.witness (by decide +kernel)
