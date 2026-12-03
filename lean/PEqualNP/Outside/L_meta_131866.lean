import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131866_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.and, [7, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131866_aux

theorem PEqualNP.Outside.L_meta_131866 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4539129980496182476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131866_aux.witness (by decide +kernel)
