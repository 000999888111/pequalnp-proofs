import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132574_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [14, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132574_aux

theorem PEqualNP.Outside.L_meta_132574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249862320201617391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132574_aux.witness (by decide +kernel)
