import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135247_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135247_aux

theorem PEqualNP.Outside.L_meta_135247 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (935640414646962312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135247_aux.witness (by decide +kernel)
