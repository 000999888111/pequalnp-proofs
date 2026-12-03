import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135504_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135504_aux

theorem PEqualNP.Outside.L_meta_135504 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441149900275115236 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135504_aux.witness (by decide +kernel)
