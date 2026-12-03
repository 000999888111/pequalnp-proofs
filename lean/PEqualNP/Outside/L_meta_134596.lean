import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134596_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134596_aux

theorem PEqualNP.Outside.L_meta_134596 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302888670757167109 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134596_aux.witness (by decide +kernel)
