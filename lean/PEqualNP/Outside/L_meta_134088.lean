import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134088_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134088_aux

theorem PEqualNP.Outside.L_meta_134088 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18324298941236706544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134088_aux.witness (by decide +kernel)
