import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135559_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135559_aux

theorem PEqualNP.Outside.L_meta_135559 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207386390404328179 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135559_aux.witness (by decide +kernel)
