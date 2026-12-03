import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135313_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135313_aux

theorem PEqualNP.Outside.L_meta_135313 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655115780491642325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135313_aux.witness (by decide +kernel)
