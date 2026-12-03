import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132254_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [15, 2]⟩,
    ⟨.or, [1, 16]⟩,
    ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132254_aux

theorem PEqualNP.Outside.L_meta_132254 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3748965249102643212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132254_aux.witness (by decide +kernel)
