import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135558_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135558_aux

theorem PEqualNP.Outside.L_meta_135558 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17558057207577232128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135558_aux.witness (by decide +kernel)
