import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134036_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134036_aux

theorem PEqualNP.Outside.L_meta_134036 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10229299578556956864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134036_aux.witness (by decide +kernel)
