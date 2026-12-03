import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132061_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [17, 13]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132061_aux

theorem PEqualNP.Outside.L_meta_132061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10064136695725362959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132061_aux.witness (by decide +kernel)
