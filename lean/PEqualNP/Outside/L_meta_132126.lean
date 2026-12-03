import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132126_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132126_aux

theorem PEqualNP.Outside.L_meta_132126 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16916270084123568131 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132126_aux.witness (by decide +kernel)
