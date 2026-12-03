import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131751_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 4]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.and, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_131751_aux

theorem PEqualNP.Outside.L_meta_131751 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229581733960361992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131751_aux.witness (by decide +kernel)
