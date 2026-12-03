import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131604_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131604_aux

theorem PEqualNP.Outside.L_meta_131604 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917267339879387596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131604_aux.witness (by decide +kernel)
