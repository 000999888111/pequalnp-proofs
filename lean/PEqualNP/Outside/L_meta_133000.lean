import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133000_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133000_aux

theorem PEqualNP.Outside.L_meta_133000 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611451308128087948 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133000_aux.witness (by decide +kernel)
