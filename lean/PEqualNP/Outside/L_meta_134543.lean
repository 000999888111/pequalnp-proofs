import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134543_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [15, 10]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134543_aux

theorem PEqualNP.Outside.L_meta_134543 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3720029368167198960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134543_aux.witness (by decide +kernel)
