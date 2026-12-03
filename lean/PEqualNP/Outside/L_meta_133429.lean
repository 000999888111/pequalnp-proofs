import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133429_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133429_aux

theorem PEqualNP.Outside.L_meta_133429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1076009432764170464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133429_aux.witness (by decide +kernel)
