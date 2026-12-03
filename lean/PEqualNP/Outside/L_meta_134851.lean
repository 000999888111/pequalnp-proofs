import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134851_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134851_aux

theorem PEqualNP.Outside.L_meta_134851 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1128729607653689480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134851_aux.witness (by decide +kernel)
