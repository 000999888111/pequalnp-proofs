import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133411_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133411_aux

theorem PEqualNP.Outside.L_meta_133411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12261753673666723882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133411_aux.witness (by decide +kernel)
