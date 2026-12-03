import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135177_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135177_aux

theorem PEqualNP.Outside.L_meta_135177 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365756534662330231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135177_aux.witness (by decide +kernel)
