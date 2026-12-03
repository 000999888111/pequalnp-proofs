import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134897_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134897_aux

theorem PEqualNP.Outside.L_meta_134897 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700013069967381845 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134897_aux.witness (by decide +kernel)
