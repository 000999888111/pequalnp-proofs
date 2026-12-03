import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134061_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134061_aux

theorem PEqualNP.Outside.L_meta_134061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9222902891134386160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134061_aux.witness (by decide +kernel)
