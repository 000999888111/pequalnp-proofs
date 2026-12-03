import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131495_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [9, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131495_aux

theorem PEqualNP.Outside.L_meta_131495 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445072310297313194 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131495_aux.witness (by decide +kernel)
