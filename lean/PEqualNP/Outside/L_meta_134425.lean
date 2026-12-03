import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134425_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [14, 0]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134425_aux

theorem PEqualNP.Outside.L_meta_134425 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12575649465945657231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134425_aux.witness (by decide +kernel)
