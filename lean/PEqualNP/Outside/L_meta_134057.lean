import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134057_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134057_aux

theorem PEqualNP.Outside.L_meta_134057 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4608308315454372522 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134057_aux.witness (by decide +kernel)
