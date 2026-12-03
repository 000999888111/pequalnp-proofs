import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131718_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 10]⟩], 17⟩

end PEqualNP.Outside.L_meta_131718_aux

theorem PEqualNP.Outside.L_meta_131718 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6195959121599817454 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131718_aux.witness (by decide +kernel)
