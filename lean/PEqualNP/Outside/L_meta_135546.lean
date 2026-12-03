import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135546_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135546_aux

theorem PEqualNP.Outside.L_meta_135546 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11534176118485527837 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135546_aux.witness (by decide +kernel)
