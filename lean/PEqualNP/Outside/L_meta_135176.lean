import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135176_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.or, [8, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135176_aux

theorem PEqualNP.Outside.L_meta_135176 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17287330706850613503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135176_aux.witness (by decide +kernel)
