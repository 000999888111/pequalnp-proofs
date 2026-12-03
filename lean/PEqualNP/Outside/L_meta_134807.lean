import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134807_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134807_aux

theorem PEqualNP.Outside.L_meta_134807 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6188124389571600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134807_aux.witness (by decide +kernel)
