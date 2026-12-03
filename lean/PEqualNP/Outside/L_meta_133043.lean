import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133043_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133043_aux

theorem PEqualNP.Outside.L_meta_133043 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441379490621812991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133043_aux.witness (by decide +kernel)
