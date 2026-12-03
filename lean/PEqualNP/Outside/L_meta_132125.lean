import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132125_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [17, 12]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132125_aux

theorem PEqualNP.Outside.L_meta_132125 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16141148231575732462 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132125_aux.witness (by decide +kernel)
