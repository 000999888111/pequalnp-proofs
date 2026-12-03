import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131486_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131486_aux

theorem PEqualNP.Outside.L_meta_131486 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516563567925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131486_aux.witness (by decide +kernel)
