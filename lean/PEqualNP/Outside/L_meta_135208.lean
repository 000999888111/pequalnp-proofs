import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135208_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135208_aux

theorem PEqualNP.Outside.L_meta_135208 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12586026042617007923 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135208_aux.witness (by decide +kernel)
