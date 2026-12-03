import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135204_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135204_aux

theorem PEqualNP.Outside.L_meta_135204 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2458968710827216650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135204_aux.witness (by decide +kernel)
