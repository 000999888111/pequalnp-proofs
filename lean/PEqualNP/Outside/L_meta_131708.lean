import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131708_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131708_aux

theorem PEqualNP.Outside.L_meta_131708 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7421773853659656072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131708_aux.witness (by decide +kernel)
