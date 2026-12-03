import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134459_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134459_aux

theorem PEqualNP.Outside.L_meta_134459 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (939244102661736584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134459_aux.witness (by decide +kernel)
