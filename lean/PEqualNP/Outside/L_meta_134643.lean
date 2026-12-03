import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134643_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134643_aux

theorem PEqualNP.Outside.L_meta_134643 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472539197177651264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134643_aux.witness (by decide +kernel)
