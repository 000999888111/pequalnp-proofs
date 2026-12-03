import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132527_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132527_aux

theorem PEqualNP.Outside.L_meta_132527 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5620576912763014304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132527_aux.witness (by decide +kernel)
