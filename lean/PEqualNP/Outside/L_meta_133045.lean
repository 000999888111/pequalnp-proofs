import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133045_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133045_aux

theorem PEqualNP.Outside.L_meta_133045 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13834274606941550581 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133045_aux.witness (by decide +kernel)
