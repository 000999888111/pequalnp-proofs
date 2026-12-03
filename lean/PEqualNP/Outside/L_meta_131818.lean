import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131818_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131818_aux

theorem PEqualNP.Outside.L_meta_131818 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574756821970308096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131818_aux.witness (by decide +kernel)
