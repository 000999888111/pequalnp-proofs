import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135503_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.or, [13, 5]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135503_aux

theorem PEqualNP.Outside.L_meta_135503 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229529281806467080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135503_aux.witness (by decide +kernel)
