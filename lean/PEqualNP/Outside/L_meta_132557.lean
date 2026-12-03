import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132557_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.and, [12, 14]⟩
  ], 15⟩

end PEqualNP.Outside.L_meta_132557_aux

theorem PEqualNP.Outside.L_meta_132557 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (768526372754184584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132557_aux.witness (by decide +kernel)
