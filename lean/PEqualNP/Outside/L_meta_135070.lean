import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135070_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [5, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [17, 9]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135070_aux

theorem PEqualNP.Outside.L_meta_135070 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14939509036366154820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135070_aux.witness (by decide +kernel)
