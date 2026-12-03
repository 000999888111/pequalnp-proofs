import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134838_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134838_aux

theorem PEqualNP.Outside.L_meta_134838 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427339016150257663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134838_aux.witness (by decide +kernel)
