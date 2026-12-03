import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133082_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133082_aux

theorem PEqualNP.Outside.L_meta_133082 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17726138224620487882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133082_aux.witness (by decide +kernel)
