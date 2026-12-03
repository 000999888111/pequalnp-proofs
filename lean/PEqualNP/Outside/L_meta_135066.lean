import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135066_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [17, 12]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135066_aux

theorem PEqualNP.Outside.L_meta_135066 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (614768321942322380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135066_aux.witness (by decide +kernel)
