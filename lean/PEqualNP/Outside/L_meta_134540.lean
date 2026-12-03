import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134540_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134540_aux

theorem PEqualNP.Outside.L_meta_134540 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766965490639183647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134540_aux.witness (by decide +kernel)
