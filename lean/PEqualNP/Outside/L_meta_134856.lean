import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134856_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134856_aux

theorem PEqualNP.Outside.L_meta_134856 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650099832923911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134856_aux.witness (by decide +kernel)
