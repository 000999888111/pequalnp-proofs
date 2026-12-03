import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134396_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [16, 7]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134396_aux

theorem PEqualNP.Outside.L_meta_134396 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16492433504475300878 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134396_aux.witness (by decide +kernel)
