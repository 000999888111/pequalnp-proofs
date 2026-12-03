import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132032_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132032_aux

theorem PEqualNP.Outside.L_meta_132032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350759641977900493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132032_aux.witness (by decide +kernel)
