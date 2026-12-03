import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134649_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134649_aux

theorem PEqualNP.Outside.L_meta_134649 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225219967706517651 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134649_aux.witness (by decide +kernel)
