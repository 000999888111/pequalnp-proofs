import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134070_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134070_aux

theorem PEqualNP.Outside.L_meta_134070 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5749495606729506816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134070_aux.witness (by decide +kernel)
