import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134880_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134880_aux

theorem PEqualNP.Outside.L_meta_134880 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15343218574108808396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134880_aux.witness (by decide +kernel)
