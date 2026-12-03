import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134039_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134039_aux

theorem PEqualNP.Outside.L_meta_134039 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (143554414828585216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134039_aux.witness (by decide +kernel)
