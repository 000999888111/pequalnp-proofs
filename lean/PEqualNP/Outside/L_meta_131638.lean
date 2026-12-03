import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131638_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131638_aux

theorem PEqualNP.Outside.L_meta_131638 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574985627748534512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131638_aux.witness (by decide +kernel)
