import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134637_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.or, [6, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134637_aux

theorem PEqualNP.Outside.L_meta_134637 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16130872800335102200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134637_aux.witness (by decide +kernel)
