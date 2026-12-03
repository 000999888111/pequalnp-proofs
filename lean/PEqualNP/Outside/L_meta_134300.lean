import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134300_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134300_aux

theorem PEqualNP.Outside.L_meta_134300 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4389532721633476800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134300_aux.witness (by decide +kernel)
