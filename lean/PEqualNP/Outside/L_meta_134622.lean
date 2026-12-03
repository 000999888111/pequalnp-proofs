import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134622_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134622_aux

theorem PEqualNP.Outside.L_meta_134622 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440833008998732241 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134622_aux.witness (by decide +kernel)
