import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131820_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [8, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131820_aux

theorem PEqualNP.Outside.L_meta_131820 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13695146227112144588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131820_aux.witness (by decide +kernel)
