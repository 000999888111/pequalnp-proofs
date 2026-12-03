import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135202_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135202_aux

theorem PEqualNP.Outside.L_meta_135202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442503123357453551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135202_aux.witness (by decide +kernel)
