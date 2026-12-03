import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134539_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [8, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134539_aux

theorem PEqualNP.Outside.L_meta_134539 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6007538365116321792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134539_aux.witness (by decide +kernel)
