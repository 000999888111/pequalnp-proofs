import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134042_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134042_aux

theorem PEqualNP.Outside.L_meta_134042 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443928226727004168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134042_aux.witness (by decide +kernel)
