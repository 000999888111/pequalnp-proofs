import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133070_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133070_aux

theorem PEqualNP.Outside.L_meta_133070 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14603977338657439744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133070_aux.witness (by decide +kernel)
