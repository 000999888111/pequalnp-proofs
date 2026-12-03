import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134079_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134079_aux

theorem PEqualNP.Outside.L_meta_134079 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5986220359569857194 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134079_aux.witness (by decide +kernel)
