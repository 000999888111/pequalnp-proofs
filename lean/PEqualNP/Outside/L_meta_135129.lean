import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135129_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135129_aux

theorem PEqualNP.Outside.L_meta_135129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766740258259207943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135129_aux.witness (by decide +kernel)
