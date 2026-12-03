import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135203_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.and, [13, 2]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135203_aux

theorem PEqualNP.Outside.L_meta_135203 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13907045284082073681 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135203_aux.witness (by decide +kernel)
