import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132360_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132360_aux

theorem PEqualNP.Outside.L_meta_132360 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17511108056838559197 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132360_aux.witness (by decide +kernel)
