import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133117_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133117_aux

theorem PEqualNP.Outside.L_meta_133117 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14467121724782873103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133117_aux.witness (by decide +kernel)
