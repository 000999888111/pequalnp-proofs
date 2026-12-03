import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135514_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_135514_aux

theorem PEqualNP.Outside.L_meta_135514 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (375493133757512442 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135514_aux.witness (by decide +kernel)
