import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131758_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [16, 6]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131758_aux

theorem PEqualNP.Outside.L_meta_131758 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982243671203160064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131758_aux.witness (by decide +kernel)
