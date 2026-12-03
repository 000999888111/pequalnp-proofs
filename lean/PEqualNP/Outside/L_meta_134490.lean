import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134490_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134490_aux

theorem PEqualNP.Outside.L_meta_134490 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12322881399643436887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134490_aux.witness (by decide +kernel)
