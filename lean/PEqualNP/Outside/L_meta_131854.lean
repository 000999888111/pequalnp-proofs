import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131854_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 2]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_131854_aux

theorem PEqualNP.Outside.L_meta_131854 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204201052176704259 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131854_aux.witness (by decide +kernel)
