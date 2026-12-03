import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134015_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134015_aux

theorem PEqualNP.Outside.L_meta_134015 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8426497317543127208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134015_aux.witness (by decide +kernel)
