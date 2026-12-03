import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132542_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [9, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132542_aux

theorem PEqualNP.Outside.L_meta_132542 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441945701870007043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132542_aux.witness (by decide +kernel)
