import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131849_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131849_aux

theorem PEqualNP.Outside.L_meta_131849 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582039382569529760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131849_aux.witness (by decide +kernel)
