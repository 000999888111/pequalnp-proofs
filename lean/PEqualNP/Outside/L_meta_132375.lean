import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132375_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132375_aux

theorem PEqualNP.Outside.L_meta_132375 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437737703114212339 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132375_aux.witness (by decide +kernel)
