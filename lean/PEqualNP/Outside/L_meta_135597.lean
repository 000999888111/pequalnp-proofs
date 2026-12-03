import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135597_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 9]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135597_aux

theorem PEqualNP.Outside.L_meta_135597 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15697666281005863162 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135597_aux.witness (by decide +kernel)
