import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132484_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [1, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132484_aux

theorem PEqualNP.Outside.L_meta_132484 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (220395786407169160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132484_aux.witness (by decide +kernel)
