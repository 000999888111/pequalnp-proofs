import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134795_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134795_aux

theorem PEqualNP.Outside.L_meta_134795 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6172746285645826570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134795_aux.witness (by decide +kernel)
