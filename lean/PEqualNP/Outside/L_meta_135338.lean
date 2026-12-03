import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135338_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135338_aux

theorem PEqualNP.Outside.L_meta_135338 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14763062227814703585 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135338_aux.witness (by decide +kernel)
