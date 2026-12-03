import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133986_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133986_aux

theorem PEqualNP.Outside.L_meta_133986 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18436561513703797507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133986_aux.witness (by decide +kernel)
