import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135553_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135553_aux

theorem PEqualNP.Outside.L_meta_135553 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2507640777107890176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135553_aux.witness (by decide +kernel)
