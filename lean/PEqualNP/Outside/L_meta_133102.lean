import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133102_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133102_aux

theorem PEqualNP.Outside.L_meta_133102 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17627181300622784375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133102_aux.witness (by decide +kernel)
