import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134093_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134093_aux

theorem PEqualNP.Outside.L_meta_134093 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14075933942026077015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134093_aux.witness (by decide +kernel)
