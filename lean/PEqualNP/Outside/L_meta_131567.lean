import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131567_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131567_aux

theorem PEqualNP.Outside.L_meta_131567 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216137491088456703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131567_aux.witness (by decide +kernel)
