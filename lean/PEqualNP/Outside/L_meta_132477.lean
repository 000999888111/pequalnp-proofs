import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132477_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132477_aux

theorem PEqualNP.Outside.L_meta_132477 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446516406685999585 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132477_aux.witness (by decide +kernel)
