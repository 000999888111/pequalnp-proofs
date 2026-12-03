import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132142_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132142_aux

theorem PEqualNP.Outside.L_meta_132142 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14772314236835399116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132142_aux.witness (by decide +kernel)
