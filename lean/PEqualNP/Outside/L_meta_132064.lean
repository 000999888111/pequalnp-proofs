import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132064_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [16, 10]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132064_aux

theorem PEqualNP.Outside.L_meta_132064 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16093612185511919616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132064_aux.witness (by decide +kernel)
