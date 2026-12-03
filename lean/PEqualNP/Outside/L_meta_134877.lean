import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134877_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134877_aux

theorem PEqualNP.Outside.L_meta_134877 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18150064921006637057 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134877_aux.witness (by decide +kernel)
