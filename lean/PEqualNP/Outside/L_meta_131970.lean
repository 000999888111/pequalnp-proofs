import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131970_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131970_aux

theorem PEqualNP.Outside.L_meta_131970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1322572816459663496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131970_aux.witness (by decide +kernel)
