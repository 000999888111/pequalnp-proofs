import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133017_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133017_aux

theorem PEqualNP.Outside.L_meta_133017 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374862401542558643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133017_aux.witness (by decide +kernel)
