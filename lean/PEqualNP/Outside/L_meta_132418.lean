import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132418_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [3, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132418_aux

theorem PEqualNP.Outside.L_meta_132418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2016235748619590400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132418_aux.witness (by decide +kernel)
