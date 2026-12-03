import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131512_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131512_aux

theorem PEqualNP.Outside.L_meta_131512 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14448828332701088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131512_aux.witness (by decide +kernel)
