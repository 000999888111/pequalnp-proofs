import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134531_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134531_aux

theorem PEqualNP.Outside.L_meta_134531 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446180874530111937 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134531_aux.witness (by decide +kernel)
