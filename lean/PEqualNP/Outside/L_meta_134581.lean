import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134581_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [13, 4]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [17, 9]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134581_aux

theorem PEqualNP.Outside.L_meta_134581 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207199508257861880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134581_aux.witness (by decide +kernel)
