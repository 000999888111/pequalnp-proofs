import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134424_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_134424_aux

theorem PEqualNP.Outside.L_meta_134424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14414580538523959536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134424_aux.witness (by decide +kernel)
