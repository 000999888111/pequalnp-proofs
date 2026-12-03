import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133138_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_133138_aux

theorem PEqualNP.Outside.L_meta_133138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4610840494970767872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133138_aux.witness (by decide +kernel)
