import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133093_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133093_aux

theorem PEqualNP.Outside.L_meta_133093 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14432559340200116319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133093_aux.witness (by decide +kernel)
