import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134269_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134269_aux

theorem PEqualNP.Outside.L_meta_134269 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11140245620092055804 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134269_aux.witness (by decide +kernel)
