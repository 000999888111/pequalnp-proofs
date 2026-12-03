import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134216_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [13, 14]⟩
  ], 15⟩

end PEqualNP.Outside.L_meta_134216_aux

theorem PEqualNP.Outside.L_meta_134216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (33776964849856624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134216_aux.witness (by decide +kernel)
