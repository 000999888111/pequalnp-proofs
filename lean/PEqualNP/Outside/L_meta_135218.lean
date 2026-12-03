import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135218_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135218_aux

theorem PEqualNP.Outside.L_meta_135218 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14898153658524995985 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135218_aux.witness (by decide +kernel)
