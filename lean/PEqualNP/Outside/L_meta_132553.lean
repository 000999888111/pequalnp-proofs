import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132553_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [10, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132553_aux

theorem PEqualNP.Outside.L_meta_132553 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187202499651329928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132553_aux.witness (by decide +kernel)
