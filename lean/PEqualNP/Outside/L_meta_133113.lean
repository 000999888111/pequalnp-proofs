import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133113_aux

theorem PEqualNP.Outside.L_meta_133113 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17167914218981691151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133113_aux.witness (by decide +kernel)
