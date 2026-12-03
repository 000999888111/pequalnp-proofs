import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134271_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134271_aux

theorem PEqualNP.Outside.L_meta_134271 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149102119481704446 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134271_aux.witness (by decide +kernel)
