import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135275_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135275_aux

theorem PEqualNP.Outside.L_meta_135275 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11548548101331926895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135275_aux.witness (by decide +kernel)
