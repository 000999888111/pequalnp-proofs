import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134066_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134066_aux

theorem PEqualNP.Outside.L_meta_134066 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829734569443657134 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134066_aux.witness (by decide +kernel)
