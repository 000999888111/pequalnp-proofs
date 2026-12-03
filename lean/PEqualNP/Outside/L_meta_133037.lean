import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133037_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133037_aux

theorem PEqualNP.Outside.L_meta_133037 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (592224382281602544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133037_aux.witness (by decide +kernel)
