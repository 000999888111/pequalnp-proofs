import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133018_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133018_aux

theorem PEqualNP.Outside.L_meta_133018 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18295504931703944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133018_aux.witness (by decide +kernel)
