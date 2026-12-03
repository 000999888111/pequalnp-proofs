import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134411_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134411_aux

theorem PEqualNP.Outside.L_meta_134411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3743337923140849162 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134411_aux.witness (by decide +kernel)
