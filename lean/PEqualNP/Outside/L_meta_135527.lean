import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135527_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 10]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135527_aux

theorem PEqualNP.Outside.L_meta_135527 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17651004376074696446 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135527_aux.witness (by decide +kernel)
