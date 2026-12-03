import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135334_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135334_aux

theorem PEqualNP.Outside.L_meta_135334 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14906011315611689200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135334_aux.witness (by decide +kernel)
