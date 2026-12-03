import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132222_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132222_aux

theorem PEqualNP.Outside.L_meta_132222 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17154192288101765393 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132222_aux.witness (by decide +kernel)
