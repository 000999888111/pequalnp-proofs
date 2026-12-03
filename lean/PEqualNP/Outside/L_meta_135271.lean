import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135271_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135271_aux

theorem PEqualNP.Outside.L_meta_135271 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746714536529887236 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135271_aux.witness (by decide +kernel)
