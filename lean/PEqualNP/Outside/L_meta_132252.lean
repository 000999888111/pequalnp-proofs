import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132252_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132252_aux

theorem PEqualNP.Outside.L_meta_132252 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12823353360433659903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132252_aux.witness (by decide +kernel)
