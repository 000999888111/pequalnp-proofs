import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131485_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [10, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131485_aux

theorem PEqualNP.Outside.L_meta_131485 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987909194902927223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131485_aux.witness (by decide +kernel)
