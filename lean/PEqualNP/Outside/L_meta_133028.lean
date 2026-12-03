import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133028_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133028_aux

theorem PEqualNP.Outside.L_meta_133028 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3720043292451159208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133028_aux.witness (by decide +kernel)
