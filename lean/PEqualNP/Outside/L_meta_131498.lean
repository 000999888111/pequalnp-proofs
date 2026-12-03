import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131498_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131498_aux

theorem PEqualNP.Outside.L_meta_131498 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16479692482552244991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131498_aux.witness (by decide +kernel)
