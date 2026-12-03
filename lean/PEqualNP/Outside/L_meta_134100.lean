import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134100_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134100_aux

theorem PEqualNP.Outside.L_meta_134100 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149064788031111152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134100_aux.witness (by decide +kernel)
