import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132451_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132451_aux

theorem PEqualNP.Outside.L_meta_132451 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339034491040281395 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132451_aux.witness (by decide +kernel)
