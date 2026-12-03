import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132431_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [4, 16]⟩,
    ⟨.or, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132431_aux

theorem PEqualNP.Outside.L_meta_132431 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17212100270798908428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132431_aux.witness (by decide +kernel)
