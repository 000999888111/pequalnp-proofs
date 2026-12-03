import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134557_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134557_aux

theorem PEqualNP.Outside.L_meta_134557 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689562934477837808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134557_aux.witness (by decide +kernel)
