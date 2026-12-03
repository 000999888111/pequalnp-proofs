import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131981_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [14, 3]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131981_aux

theorem PEqualNP.Outside.L_meta_131981 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445864122406952752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131981_aux.witness (by decide +kernel)
