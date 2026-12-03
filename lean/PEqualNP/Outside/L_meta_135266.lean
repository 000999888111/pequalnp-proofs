import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135266_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [13, 2]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135266_aux

theorem PEqualNP.Outside.L_meta_135266 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216137555781414992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135266_aux.witness (by decide +kernel)
