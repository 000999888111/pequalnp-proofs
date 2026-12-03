import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132399_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132399_aux

theorem PEqualNP.Outside.L_meta_132399 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369629823691163903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132399_aux.witness (by decide +kernel)
