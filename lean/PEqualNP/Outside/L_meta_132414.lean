import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132414_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [16, 6]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132414_aux

theorem PEqualNP.Outside.L_meta_132414 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17605947827464105710 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132414_aux.witness (by decide +kernel)
