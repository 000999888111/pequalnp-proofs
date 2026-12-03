import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134059_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134059_aux

theorem PEqualNP.Outside.L_meta_134059 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369882640353386725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134059_aux.witness (by decide +kernel)
