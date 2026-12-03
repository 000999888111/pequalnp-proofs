import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133155_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133155_aux

theorem PEqualNP.Outside.L_meta_133155 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18435462894005234451 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133155_aux.witness (by decide +kernel)
