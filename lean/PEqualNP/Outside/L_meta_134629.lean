import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134629_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134629_aux

theorem PEqualNP.Outside.L_meta_134629 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216739916830234572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134629_aux.witness (by decide +kernel)
