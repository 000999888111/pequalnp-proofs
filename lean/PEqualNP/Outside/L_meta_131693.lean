import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131693_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131693_aux

theorem PEqualNP.Outside.L_meta_131693 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4030212476647698660 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131693_aux.witness (by decide +kernel)
