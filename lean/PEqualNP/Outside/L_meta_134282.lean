import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134282_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134282_aux

theorem PEqualNP.Outside.L_meta_134282 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363059871805983428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134282_aux.witness (by decide +kernel)
