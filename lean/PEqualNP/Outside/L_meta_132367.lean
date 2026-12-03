import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132367_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [13, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132367_aux

theorem PEqualNP.Outside.L_meta_132367 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432449348534382341 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132367_aux.witness (by decide +kernel)
