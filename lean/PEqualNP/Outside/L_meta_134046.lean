import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134046_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134046_aux

theorem PEqualNP.Outside.L_meta_134046 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158452128843746565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134046_aux.witness (by decide +kernel)
