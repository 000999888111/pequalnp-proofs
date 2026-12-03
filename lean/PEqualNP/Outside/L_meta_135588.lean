import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135588_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_135588_aux

theorem PEqualNP.Outside.L_meta_135588 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18141349289098675471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135588_aux.witness (by decide +kernel)
