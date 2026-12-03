import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135257_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135257_aux

theorem PEqualNP.Outside.L_meta_135257 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17654110720033308458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135257_aux.witness (by decide +kernel)
