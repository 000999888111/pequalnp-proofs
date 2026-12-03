import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132439_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132439_aux

theorem PEqualNP.Outside.L_meta_132439 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12151837297947495552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132439_aux.witness (by decide +kernel)
