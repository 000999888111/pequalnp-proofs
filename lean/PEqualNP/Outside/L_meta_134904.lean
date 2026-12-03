import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134904_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134904_aux

theorem PEqualNP.Outside.L_meta_134904 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17305064489806701175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134904_aux.witness (by decide +kernel)
