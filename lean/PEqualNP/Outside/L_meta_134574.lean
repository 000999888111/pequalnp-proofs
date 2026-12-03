import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134574_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [14, 4]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [16, 12]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134574_aux

theorem PEqualNP.Outside.L_meta_134574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369634004623688448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134574_aux.witness (by decide +kernel)
