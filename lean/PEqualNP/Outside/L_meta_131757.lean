import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131757_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131757_aux

theorem PEqualNP.Outside.L_meta_131757 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131837568963543132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131757_aux.witness (by decide +kernel)
