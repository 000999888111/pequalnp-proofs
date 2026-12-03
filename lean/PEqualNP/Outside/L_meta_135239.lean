import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135239_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135239_aux

theorem PEqualNP.Outside.L_meta_135239 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17543547462323539727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135239_aux.witness (by decide +kernel)
