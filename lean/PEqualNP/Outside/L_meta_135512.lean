import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135512_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135512_aux

theorem PEqualNP.Outside.L_meta_135512 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17654584651958038527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135512_aux.witness (by decide +kernel)
