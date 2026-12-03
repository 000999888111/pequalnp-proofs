import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132224_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 16]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132224_aux

theorem PEqualNP.Outside.L_meta_132224 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12105954342717947352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132224_aux.witness (by decide +kernel)
