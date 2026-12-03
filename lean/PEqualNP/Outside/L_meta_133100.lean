import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133100_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133100_aux

theorem PEqualNP.Outside.L_meta_133100 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868329326784806690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133100_aux.witness (by decide +kernel)
