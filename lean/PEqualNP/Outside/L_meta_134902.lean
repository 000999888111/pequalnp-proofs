import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134902_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134902_aux

theorem PEqualNP.Outside.L_meta_134902 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9851773720748219733 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134902_aux.witness (by decide +kernel)
