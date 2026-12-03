import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134613_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134613_aux

theorem PEqualNP.Outside.L_meta_134613 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18196864293968822016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134613_aux.witness (by decide +kernel)
