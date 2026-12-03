import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135157_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135157_aux

theorem PEqualNP.Outside.L_meta_135157 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18301782259961172479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135157_aux.witness (by decide +kernel)
