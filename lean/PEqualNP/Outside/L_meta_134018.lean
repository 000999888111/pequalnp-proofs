import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134018_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134018_aux

theorem PEqualNP.Outside.L_meta_134018 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433977099953237453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134018_aux.witness (by decide +kernel)
