import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135333_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135333_aux

theorem PEqualNP.Outside.L_meta_135333 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758014572065346896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135333_aux.witness (by decide +kernel)
