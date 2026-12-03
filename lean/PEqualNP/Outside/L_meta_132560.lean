import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132560_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [11, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_132560_aux

theorem PEqualNP.Outside.L_meta_132560 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16126368822865387359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132560_aux.witness (by decide +kernel)
