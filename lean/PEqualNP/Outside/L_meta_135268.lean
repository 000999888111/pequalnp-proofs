import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135268_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135268_aux

theorem PEqualNP.Outside.L_meta_135268 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872223699864390432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135268_aux.witness (by decide +kernel)
