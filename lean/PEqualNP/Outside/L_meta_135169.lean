import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135169_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135169_aux

theorem PEqualNP.Outside.L_meta_135169 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1147872470886973166 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135169_aux.witness (by decide +kernel)
