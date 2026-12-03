import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135305_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135305_aux

theorem PEqualNP.Outside.L_meta_135305 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444623132825223939 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135305_aux.witness (by decide +kernel)
