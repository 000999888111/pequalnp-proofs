import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135505_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135505_aux

theorem PEqualNP.Outside.L_meta_135505 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148925638198632202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135505_aux.witness (by decide +kernel)
