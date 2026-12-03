import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135267_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.or, [16, 9]⟩], 17⟩

end PEqualNP.Outside.L_meta_135267_aux

theorem PEqualNP.Outside.L_meta_135267 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15408450127249002464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135267_aux.witness (by decide +kernel)
