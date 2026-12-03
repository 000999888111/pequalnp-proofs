import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134343_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134343_aux

theorem PEqualNP.Outside.L_meta_134343 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838258005257277199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134343_aux.witness (by decide +kernel)
