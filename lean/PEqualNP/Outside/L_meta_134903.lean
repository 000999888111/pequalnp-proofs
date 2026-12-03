import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134903_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134903_aux

theorem PEqualNP.Outside.L_meta_134903 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6004392189847724032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134903_aux.witness (by decide +kernel)
