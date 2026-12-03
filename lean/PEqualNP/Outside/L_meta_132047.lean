import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132047_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132047_aux

theorem PEqualNP.Outside.L_meta_132047 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2233255523063488512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132047_aux.witness (by decide +kernel)
