import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133107_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133107_aux

theorem PEqualNP.Outside.L_meta_133107 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17546304932527796304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133107_aux.witness (by decide +kernel)
