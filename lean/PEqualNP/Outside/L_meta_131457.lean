import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131457_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [10, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131457_aux

theorem PEqualNP.Outside.L_meta_131457 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799981290506856239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131457_aux.witness (by decide +kernel)
