import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135301_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [14, 3]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_135301_aux

theorem PEqualNP.Outside.L_meta_135301 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12292875422766407455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135301_aux.witness (by decide +kernel)
