import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132519_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132519_aux

theorem PEqualNP.Outside.L_meta_132519 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14736002833578996735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132519_aux.witness (by decide +kernel)
