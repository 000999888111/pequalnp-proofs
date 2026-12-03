import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135286_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135286_aux

theorem PEqualNP.Outside.L_meta_135286 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (960691686764232896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135286_aux.witness (by decide +kernel)
