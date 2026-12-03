import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132410_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [0, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132410_aux

theorem PEqualNP.Outside.L_meta_132410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16933309420935356576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132410_aux.witness (by decide +kernel)
