import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134559_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134559_aux

theorem PEqualNP.Outside.L_meta_134559 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17010996378171563871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134559_aux.witness (by decide +kernel)
