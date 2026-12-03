import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134503_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134503_aux

theorem PEqualNP.Outside.L_meta_134503 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17655649892062689288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134503_aux.witness (by decide +kernel)
