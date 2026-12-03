import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132052_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132052_aux

theorem PEqualNP.Outside.L_meta_132052 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11651094887766547729 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132052_aux.witness (by decide +kernel)
