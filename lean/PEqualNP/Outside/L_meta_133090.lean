import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133090_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133090_aux

theorem PEqualNP.Outside.L_meta_133090 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17712464692112212202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133090_aux.witness (by decide +kernel)
