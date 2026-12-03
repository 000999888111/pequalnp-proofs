import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131755_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131755_aux

theorem PEqualNP.Outside.L_meta_131755 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422537294074007311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131755_aux.witness (by decide +kernel)
