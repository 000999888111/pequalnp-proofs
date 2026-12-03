import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134552_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134552_aux

theorem PEqualNP.Outside.L_meta_134552 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12451344660498483448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134552_aux.witness (by decide +kernel)
