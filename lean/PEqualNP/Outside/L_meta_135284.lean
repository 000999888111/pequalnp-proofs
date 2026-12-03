import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135284_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135284_aux

theorem PEqualNP.Outside.L_meta_135284 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6845691339592091648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135284_aux.witness (by decide +kernel)
