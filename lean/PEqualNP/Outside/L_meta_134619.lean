import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134619_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134619_aux

theorem PEqualNP.Outside.L_meta_134619 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5782726705859570344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134619_aux.witness (by decide +kernel)
