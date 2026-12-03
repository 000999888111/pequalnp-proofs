import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131511_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131511_aux

theorem PEqualNP.Outside.L_meta_131511 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223222464887095424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131511_aux.witness (by decide +kernel)
