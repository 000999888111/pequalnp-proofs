import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131551_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131551_aux

theorem PEqualNP.Outside.L_meta_131551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14429745139250856191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131551_aux.witness (by decide +kernel)
