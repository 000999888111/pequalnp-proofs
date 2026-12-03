import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135285_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135285_aux

theorem PEqualNP.Outside.L_meta_135285 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659513689032357879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135285_aux.witness (by decide +kernel)
