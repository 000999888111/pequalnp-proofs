import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133077_aux

theorem PEqualNP.Outside.L_meta_133077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5642709798367587840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133077_aux.witness (by decide +kernel)
