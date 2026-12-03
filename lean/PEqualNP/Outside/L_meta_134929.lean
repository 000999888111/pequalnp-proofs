import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134929_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134929_aux

theorem PEqualNP.Outside.L_meta_134929 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17577816542532378879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134929_aux.witness (by decide +kernel)
