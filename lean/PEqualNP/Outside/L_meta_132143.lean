import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132143_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132143_aux

theorem PEqualNP.Outside.L_meta_132143 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216453522717211376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132143_aux.witness (by decide +kernel)
