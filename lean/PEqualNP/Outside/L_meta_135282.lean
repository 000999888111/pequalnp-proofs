import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135282_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135282_aux

theorem PEqualNP.Outside.L_meta_135282 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10376217580938408674 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135282_aux.witness (by decide +kernel)
