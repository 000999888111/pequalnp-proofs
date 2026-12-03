import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131722_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [14, 1]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131722_aux

theorem PEqualNP.Outside.L_meta_131722 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10209341422514798540 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131722_aux.witness (by decide +kernel)
