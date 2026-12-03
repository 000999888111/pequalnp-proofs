import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131880_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_131880_aux

theorem PEqualNP.Outside.L_meta_131880 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3673301962187616268 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131880_aux.witness (by decide +kernel)
