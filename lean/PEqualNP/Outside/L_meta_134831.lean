import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134831_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134831_aux

theorem PEqualNP.Outside.L_meta_134831 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363611836039548111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134831_aux.witness (by decide +kernel)
