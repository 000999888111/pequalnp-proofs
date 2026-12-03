import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132221_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.or, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132221_aux

theorem PEqualNP.Outside.L_meta_132221 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445746801446005248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132221_aux.witness (by decide +kernel)
