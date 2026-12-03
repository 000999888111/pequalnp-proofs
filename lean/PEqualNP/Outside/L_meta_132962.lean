import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132962_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132962_aux

theorem PEqualNP.Outside.L_meta_132962 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16914324428823425907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132962_aux.witness (by decide +kernel)
