import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131611_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131611_aux

theorem PEqualNP.Outside.L_meta_131611 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13473698012577136644 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131611_aux.witness (by decide +kernel)
