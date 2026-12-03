import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135321_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135321_aux

theorem PEqualNP.Outside.L_meta_135321 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917482577565636032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135321_aux.witness (by decide +kernel)
