import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131768_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [14, 2]⟩,
    ⟨.or, [15, 10]⟩], 16⟩

end PEqualNP.Outside.L_meta_131768_aux

theorem PEqualNP.Outside.L_meta_131768 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440622959329591520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131768_aux.witness (by decide +kernel)
