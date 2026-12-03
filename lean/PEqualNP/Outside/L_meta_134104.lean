import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134104_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134104_aux

theorem PEqualNP.Outside.L_meta_134104 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9841960300361059468 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134104_aux.witness (by decide +kernel)
