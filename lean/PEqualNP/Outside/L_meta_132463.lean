import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132463_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132463_aux

theorem PEqualNP.Outside.L_meta_132463 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6339946395579450248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132463_aux.witness (by decide +kernel)
