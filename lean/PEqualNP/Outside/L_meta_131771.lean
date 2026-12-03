import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131771_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_131771_aux

theorem PEqualNP.Outside.L_meta_131771 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084391222822022927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131771_aux.witness (by decide +kernel)
