import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131676_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131676_aux

theorem PEqualNP.Outside.L_meta_131676 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6339998658291891968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131676_aux.witness (by decide +kernel)
