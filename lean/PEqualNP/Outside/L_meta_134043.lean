import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134043_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134043_aux

theorem PEqualNP.Outside.L_meta_134043 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13522902086827701184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134043_aux.witness (by decide +kernel)
