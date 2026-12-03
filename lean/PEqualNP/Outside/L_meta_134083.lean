import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134083_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134083_aux

theorem PEqualNP.Outside.L_meta_134083 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446660102797669139 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134083_aux.witness (by decide +kernel)
