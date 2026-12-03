import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131605_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131605_aux

theorem PEqualNP.Outside.L_meta_131605 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14483515689190513242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131605_aux.witness (by decide +kernel)
