import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132428_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132428_aux

theorem PEqualNP.Outside.L_meta_132428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18407599557081294663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132428_aux.witness (by decide +kernel)
