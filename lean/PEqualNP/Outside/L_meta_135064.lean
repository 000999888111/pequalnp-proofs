import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135064_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 2]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135064_aux

theorem PEqualNP.Outside.L_meta_135064 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72044347502820090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135064_aux.witness (by decide +kernel)
