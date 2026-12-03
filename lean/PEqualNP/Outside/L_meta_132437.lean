import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132437_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [8, 8]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132437_aux

theorem PEqualNP.Outside.L_meta_132437 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15693060911188866042 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132437_aux.witness (by decide +kernel)
