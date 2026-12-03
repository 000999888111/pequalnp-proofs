import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132347_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [17, 13]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132347_aux

theorem PEqualNP.Outside.L_meta_132347 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17285078156377702657 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132347_aux.witness (by decide +kernel)
