import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131032_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [10, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131032_aux

theorem PEqualNP.Outside.L_meta_131032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1225279269882625706 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131032_aux.witness (by decide +kernel)
