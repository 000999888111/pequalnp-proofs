import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132540_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132540_aux

theorem PEqualNP.Outside.L_meta_132540 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446312472698582886 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132540_aux.witness (by decide +kernel)
