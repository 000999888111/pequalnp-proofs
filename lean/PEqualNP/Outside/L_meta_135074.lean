import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135074_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135074_aux

theorem PEqualNP.Outside.L_meta_135074 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149707385273408797 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135074_aux.witness (by decide +kernel)
