import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132970_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [13, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132970_aux

theorem PEqualNP.Outside.L_meta_132970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1295930569954693392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132970_aux.witness (by decide +kernel)
