import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134641_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134641_aux

theorem PEqualNP.Outside.L_meta_134641 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557642309288258248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134641_aux.witness (by decide +kernel)
