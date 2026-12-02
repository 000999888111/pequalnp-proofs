import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131111_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131111_aux

theorem PEqualNP.Outside.L_meta_131111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411777945036071855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131111_aux.witness (by decide +kernel)
