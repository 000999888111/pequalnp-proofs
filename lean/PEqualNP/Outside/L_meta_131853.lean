import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131853_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.and, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_131853_aux

theorem PEqualNP.Outside.L_meta_131853 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22694798867865804 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131853_aux.witness (by decide +kernel)
