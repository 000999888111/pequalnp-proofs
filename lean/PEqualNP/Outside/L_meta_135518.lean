import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135518_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135518_aux

theorem PEqualNP.Outside.L_meta_135518 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084480250167189343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135518_aux.witness (by decide +kernel)
