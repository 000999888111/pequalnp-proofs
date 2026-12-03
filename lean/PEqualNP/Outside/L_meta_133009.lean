import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133009_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133009_aux

theorem PEqualNP.Outside.L_meta_133009 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505387764991172 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133009_aux.witness (by decide +kernel)
