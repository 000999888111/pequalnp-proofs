import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131112_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131112_aux

theorem PEqualNP.Outside.L_meta_131112 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14434037152590465786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131112_aux.witness (by decide +kernel)
