import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133032_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133032_aux

theorem PEqualNP.Outside.L_meta_133032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13825411971553243376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133032_aux.witness (by decide +kernel)
