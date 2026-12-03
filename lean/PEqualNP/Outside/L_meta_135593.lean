import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135593_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 8]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135593_aux

theorem PEqualNP.Outside.L_meta_135593 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446690214461820675 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135593_aux.witness (by decide +kernel)
