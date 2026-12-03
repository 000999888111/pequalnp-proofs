import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131471_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131471_aux

theorem PEqualNP.Outside.L_meta_131471 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23963194676423274 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131471_aux.witness (by decide +kernel)
