import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131549_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131549_aux

theorem PEqualNP.Outside.L_meta_131549 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (220485113761227434 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131549_aux.witness (by decide +kernel)
