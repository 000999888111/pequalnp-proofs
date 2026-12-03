import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134585_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134585_aux

theorem PEqualNP.Outside.L_meta_134585 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16915566383830401029 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134585_aux.witness (by decide +kernel)
