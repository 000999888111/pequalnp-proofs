import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134463_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134463_aux

theorem PEqualNP.Outside.L_meta_134463 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8141629238551511176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134463_aux.witness (by decide +kernel)
