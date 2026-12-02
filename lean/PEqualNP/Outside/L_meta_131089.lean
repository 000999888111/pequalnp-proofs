import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131089_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131089_aux

theorem PEqualNP.Outside.L_meta_131089 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4181813036706693120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131089_aux.witness (by decide +kernel)
