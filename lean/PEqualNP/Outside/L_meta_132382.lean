import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132382_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132382_aux

theorem PEqualNP.Outside.L_meta_132382 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17931627639220535381 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132382_aux.witness (by decide +kernel)
