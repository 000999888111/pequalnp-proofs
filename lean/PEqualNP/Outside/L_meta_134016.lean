import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134016_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134016_aux

theorem PEqualNP.Outside.L_meta_134016 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423077927378807488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134016_aux.witness (by decide +kernel)
