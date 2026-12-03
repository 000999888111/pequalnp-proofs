import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134888_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134888_aux

theorem PEqualNP.Outside.L_meta_134888 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15602960164372673331 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134888_aux.witness (by decide +kernel)
