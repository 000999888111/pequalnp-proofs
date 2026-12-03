import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134854_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134854_aux

theorem PEqualNP.Outside.L_meta_134854 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18155119439324095989 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134854_aux.witness (by decide +kernel)
