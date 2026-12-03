import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133984_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133984_aux

theorem PEqualNP.Outside.L_meta_133984 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15620885665649044031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133984_aux.witness (by decide +kernel)
