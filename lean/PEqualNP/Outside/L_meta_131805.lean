import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131805_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_131805_aux

theorem PEqualNP.Outside.L_meta_131805 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4336045190704835072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131805_aux.witness (by decide +kernel)
