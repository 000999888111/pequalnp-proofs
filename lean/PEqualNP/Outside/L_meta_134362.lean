import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134362_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134362_aux

theorem PEqualNP.Outside.L_meta_134362 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427695155523630 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134362_aux.witness (by decide +kernel)
