import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132415_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132415_aux

theorem PEqualNP.Outside.L_meta_132415 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18212781193592625232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132415_aux.witness (by decide +kernel)
