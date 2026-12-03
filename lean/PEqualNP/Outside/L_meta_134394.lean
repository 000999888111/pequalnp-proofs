import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134394_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [12, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134394_aux

theorem PEqualNP.Outside.L_meta_134394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6859931331659361440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134394_aux.witness (by decide +kernel)
