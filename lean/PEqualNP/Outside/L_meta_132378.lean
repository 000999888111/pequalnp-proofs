import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132378_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [16, 12]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132378_aux

theorem PEqualNP.Outside.L_meta_132378 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3612466412408979584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132378_aux.witness (by decide +kernel)
