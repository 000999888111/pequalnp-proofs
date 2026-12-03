import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134099_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134099_aux

theorem PEqualNP.Outside.L_meta_134099 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (76843844048619648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134099_aux.witness (by decide +kernel)
