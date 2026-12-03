import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134096_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134096_aux

theorem PEqualNP.Outside.L_meta_134096 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16861542099319733055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134096_aux.witness (by decide +kernel)
