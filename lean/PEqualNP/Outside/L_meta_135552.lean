import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135552_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135552_aux

theorem PEqualNP.Outside.L_meta_135552 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196728492062685872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135552_aux.witness (by decide +kernel)
