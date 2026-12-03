import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132157_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132157_aux

theorem PEqualNP.Outside.L_meta_132157 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14371975616354888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132157_aux.witness (by decide +kernel)
