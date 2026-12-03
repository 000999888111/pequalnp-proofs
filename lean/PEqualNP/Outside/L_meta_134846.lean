import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134846_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134846_aux

theorem PEqualNP.Outside.L_meta_134846 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293654826595411824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134846_aux.witness (by decide +kernel)
