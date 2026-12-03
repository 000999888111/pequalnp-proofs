import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135555_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [15, 9]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_135555_aux

theorem PEqualNP.Outside.L_meta_135555 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17717255418807386094 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135555_aux.witness (by decide +kernel)
