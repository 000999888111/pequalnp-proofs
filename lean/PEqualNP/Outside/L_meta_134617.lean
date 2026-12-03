import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134617_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134617_aux

theorem PEqualNP.Outside.L_meta_134617 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15099111164363149587 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134617_aux.witness (by decide +kernel)
