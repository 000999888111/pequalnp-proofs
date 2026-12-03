import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132225_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132225_aux

theorem PEqualNP.Outside.L_meta_132225 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6152005534739364464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132225_aux.witness (by decide +kernel)
