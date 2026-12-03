import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134044_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.and, [14, 3]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134044_aux

theorem PEqualNP.Outside.L_meta_134044 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742755053992945 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134044_aux.witness (by decide +kernel)
