import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131445_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131445_aux

theorem PEqualNP.Outside.L_meta_131445 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756607195748107535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131445_aux.witness (by decide +kernel)
