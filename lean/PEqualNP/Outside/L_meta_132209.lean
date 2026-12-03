import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132209_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [13, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132209_aux

theorem PEqualNP.Outside.L_meta_132209 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294089725803787002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132209_aux.witness (by decide +kernel)
