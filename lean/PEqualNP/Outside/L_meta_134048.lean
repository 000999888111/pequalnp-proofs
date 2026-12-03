import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134048_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134048_aux

theorem PEqualNP.Outside.L_meta_134048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18052918358810054963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134048_aux.witness (by decide +kernel)
