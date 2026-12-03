import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135236_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135236_aux

theorem PEqualNP.Outside.L_meta_135236 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574343727482073088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135236_aux.witness (by decide +kernel)
