import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134021_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134021_aux

theorem PEqualNP.Outside.L_meta_134021 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446723036633230473 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134021_aux.witness (by decide +kernel)
