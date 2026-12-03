import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134647_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134647_aux

theorem PEqualNP.Outside.L_meta_134647 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974291047339724542 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134647_aux.witness (by decide +kernel)
