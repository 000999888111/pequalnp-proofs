import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131659_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131659_aux

theorem PEqualNP.Outside.L_meta_131659 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9164891474388380908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131659_aux.witness (by decide +kernel)
