import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134506_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134506_aux

theorem PEqualNP.Outside.L_meta_134506 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6340892350032706288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134506_aux.witness (by decide +kernel)
