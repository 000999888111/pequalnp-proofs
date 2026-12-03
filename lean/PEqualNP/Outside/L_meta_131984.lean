import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131984_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 2]⟩,
    ⟨.and, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_131984_aux

theorem PEqualNP.Outside.L_meta_131984 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12313479944081702852 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131984_aux.witness (by decide +kernel)
