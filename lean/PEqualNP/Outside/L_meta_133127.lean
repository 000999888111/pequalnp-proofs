import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133127_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133127_aux

theorem PEqualNP.Outside.L_meta_133127 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15968019352923521264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133127_aux.witness (by decide +kernel)
