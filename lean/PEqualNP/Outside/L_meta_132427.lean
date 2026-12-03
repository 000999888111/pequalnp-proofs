import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132427_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [14, 4]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132427_aux

theorem PEqualNP.Outside.L_meta_132427 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3332432827873442304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132427_aux.witness (by decide +kernel)
