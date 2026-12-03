import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135496_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135496_aux

theorem PEqualNP.Outside.L_meta_135496 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6485282420701548270 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135496_aux.witness (by decide +kernel)
