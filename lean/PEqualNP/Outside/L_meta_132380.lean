import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132380_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132380_aux

theorem PEqualNP.Outside.L_meta_132380 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2373362846621748428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132380_aux.witness (by decide +kernel)
