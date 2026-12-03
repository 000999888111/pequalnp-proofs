import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134020_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134020_aux

theorem PEqualNP.Outside.L_meta_134020 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3478168987628793068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134020_aux.witness (by decide +kernel)
