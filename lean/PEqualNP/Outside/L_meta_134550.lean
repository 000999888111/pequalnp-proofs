import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134550_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [7, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134550_aux

theorem PEqualNP.Outside.L_meta_134550 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388505979887791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134550_aux.witness (by decide +kernel)
