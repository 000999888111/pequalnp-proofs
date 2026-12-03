import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134014_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [8, 16]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134014_aux

theorem PEqualNP.Outside.L_meta_134014 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723904792620690560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134014_aux.witness (by decide +kernel)
