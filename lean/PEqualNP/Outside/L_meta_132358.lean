import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132358_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132358_aux

theorem PEqualNP.Outside.L_meta_132358 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16933534598556730306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132358_aux.witness (by decide +kernel)
