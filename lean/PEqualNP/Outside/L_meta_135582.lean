import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135582_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135582_aux

theorem PEqualNP.Outside.L_meta_135582 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446593365186213614 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135582_aux.witness (by decide +kernel)
