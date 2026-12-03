import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134794_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134794_aux

theorem PEqualNP.Outside.L_meta_134794 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10343090534279705202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134794_aux.witness (by decide +kernel)
