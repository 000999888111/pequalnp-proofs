import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134504_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134504_aux

theorem PEqualNP.Outside.L_meta_134504 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18063088955721315123 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134504_aux.witness (by decide +kernel)
