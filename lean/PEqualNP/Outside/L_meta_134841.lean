import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134841_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134841_aux

theorem PEqualNP.Outside.L_meta_134841 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17173426339233812046 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134841_aux.witness (by decide +kernel)
