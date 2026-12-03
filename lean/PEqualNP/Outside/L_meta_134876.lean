import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134876_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134876_aux

theorem PEqualNP.Outside.L_meta_134876 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379188982070103240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134876_aux.witness (by decide +kernel)
