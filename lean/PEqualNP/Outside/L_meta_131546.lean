import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131546_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131546_aux

theorem PEqualNP.Outside.L_meta_131546 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17822891058829132028 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131546_aux.witness (by decide +kernel)
