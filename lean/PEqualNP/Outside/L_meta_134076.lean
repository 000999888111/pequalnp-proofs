import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134076_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134076_aux

theorem PEqualNP.Outside.L_meta_134076 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374685161019406933 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134076_aux.witness (by decide +kernel)
