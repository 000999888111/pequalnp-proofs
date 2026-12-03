import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135341_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_135341_aux

theorem PEqualNP.Outside.L_meta_135341 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3742586949321381632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135341_aux.witness (by decide +kernel)
