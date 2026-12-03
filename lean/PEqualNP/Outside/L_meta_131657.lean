import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131657_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [6, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131657_aux

theorem PEqualNP.Outside.L_meta_131657 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17359687716890620466 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131657_aux.witness (by decide +kernel)
