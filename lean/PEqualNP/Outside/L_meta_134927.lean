import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134927_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134927_aux

theorem PEqualNP.Outside.L_meta_134927 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9263764247925478868 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134927_aux.witness (by decide +kernel)
