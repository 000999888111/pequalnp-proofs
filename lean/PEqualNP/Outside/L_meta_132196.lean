import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132196_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132196_aux

theorem PEqualNP.Outside.L_meta_132196 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11569641956229451535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132196_aux.witness (by decide +kernel)
