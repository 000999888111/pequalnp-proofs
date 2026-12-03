import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135299_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_135299_aux

theorem PEqualNP.Outside.L_meta_135299 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738289955822759333 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135299_aux.witness (by decide +kernel)
