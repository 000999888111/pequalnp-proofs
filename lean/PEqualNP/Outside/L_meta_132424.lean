import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132424_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132424_aux

theorem PEqualNP.Outside.L_meta_132424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18359148183358887253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132424_aux.witness (by decide +kernel)
