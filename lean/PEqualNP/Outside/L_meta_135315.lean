import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135315_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135315_aux

theorem PEqualNP.Outside.L_meta_135315 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867530172485992450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135315_aux.witness (by decide +kernel)
