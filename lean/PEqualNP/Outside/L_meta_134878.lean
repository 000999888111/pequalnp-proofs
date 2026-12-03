import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134878_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.and, [16, 12]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134878_aux

theorem PEqualNP.Outside.L_meta_134878 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12442509677434821904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134878_aux.witness (by decide +kernel)
