import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134567_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134567_aux

theorem PEqualNP.Outside.L_meta_134567 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4639533273194884768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134567_aux.witness (by decide +kernel)
