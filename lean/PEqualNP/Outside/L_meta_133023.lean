import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133023_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133023_aux

theorem PEqualNP.Outside.L_meta_133023 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17169750325745100 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133023_aux.witness (by decide +kernel)
