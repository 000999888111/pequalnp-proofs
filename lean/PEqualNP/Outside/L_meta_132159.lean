import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132159_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [8, 16]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132159_aux

theorem PEqualNP.Outside.L_meta_132159 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472535815169262796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132159_aux.witness (by decide +kernel)
