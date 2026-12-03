import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134033_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134033_aux

theorem PEqualNP.Outside.L_meta_134033 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6512188484204096748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134033_aux.witness (by decide +kernel)
