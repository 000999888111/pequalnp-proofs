import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134399_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134399_aux

theorem PEqualNP.Outside.L_meta_134399 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229705755496279295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134399_aux.witness (by decide +kernel)
