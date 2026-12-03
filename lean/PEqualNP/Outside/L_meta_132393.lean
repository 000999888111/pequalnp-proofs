import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132393_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132393_aux

theorem PEqualNP.Outside.L_meta_132393 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151337632326009032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132393_aux.witness (by decide +kernel)
