import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135238_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135238_aux

theorem PEqualNP.Outside.L_meta_135238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770831205128702643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135238_aux.witness (by decide +kernel)
