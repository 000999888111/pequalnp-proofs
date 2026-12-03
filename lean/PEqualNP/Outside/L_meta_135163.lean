import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135163_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135163_aux

theorem PEqualNP.Outside.L_meta_135163 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17618350576968463735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135163_aux.witness (by decide +kernel)
