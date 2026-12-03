import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132390_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [7]⟩,
    ⟨.or, [3, 9]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [0, 4]⟩,
    ⟨.not, [11]⟩, ⟨.and, [8, 14]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [10, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132390_aux

theorem PEqualNP.Outside.L_meta_132390 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17903963733260443680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132390_aux.witness (by decide +kernel)
