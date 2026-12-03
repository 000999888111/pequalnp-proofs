import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132251_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.not, [17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132251_aux

theorem PEqualNP.Outside.L_meta_132251 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4668057771075924216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132251_aux.witness (by decide +kernel)
