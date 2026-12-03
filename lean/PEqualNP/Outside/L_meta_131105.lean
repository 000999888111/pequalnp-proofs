import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131105_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_131105_aux

theorem PEqualNP.Outside.L_meta_131105 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641735390825557 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131105_aux.witness (by decide +kernel)
