import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135519_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135519_aux

theorem PEqualNP.Outside.L_meta_135519 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369886983145595511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135519_aux.witness (by decide +kernel)
