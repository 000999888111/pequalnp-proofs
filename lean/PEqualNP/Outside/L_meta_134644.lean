import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134644_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134644_aux

theorem PEqualNP.Outside.L_meta_134644 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12306103367561707468 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134644_aux.witness (by decide +kernel)
