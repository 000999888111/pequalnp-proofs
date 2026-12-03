import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134895_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134895_aux

theorem PEqualNP.Outside.L_meta_134895 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12628004362069737408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134895_aux.witness (by decide +kernel)
