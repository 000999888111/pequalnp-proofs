import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132282_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132282_aux

theorem PEqualNP.Outside.L_meta_132282 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987234548045779230 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132282_aux.witness (by decide +kernel)
