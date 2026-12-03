import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134609_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.and, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134609_aux

theorem PEqualNP.Outside.L_meta_134609 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17650949189765922816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134609_aux.witness (by decide +kernel)
