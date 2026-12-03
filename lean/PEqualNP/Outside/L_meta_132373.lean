import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132373_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132373_aux

theorem PEqualNP.Outside.L_meta_132373 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6003952860525032384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132373_aux.witness (by decide +kernel)
