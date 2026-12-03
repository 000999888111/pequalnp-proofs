import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132422_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132422_aux

theorem PEqualNP.Outside.L_meta_132422 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441678550334500526 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132422_aux.witness (by decide +kernel)
