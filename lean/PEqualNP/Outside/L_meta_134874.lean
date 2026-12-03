import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134874_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134874_aux

theorem PEqualNP.Outside.L_meta_134874 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682066104873402127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134874_aux.witness (by decide +kernel)
