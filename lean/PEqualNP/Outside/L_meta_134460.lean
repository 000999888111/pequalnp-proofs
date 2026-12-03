import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134460_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_134460_aux

theorem PEqualNP.Outside.L_meta_134460 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738539468634263301 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134460_aux.witness (by decide +kernel)
