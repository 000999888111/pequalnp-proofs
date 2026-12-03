import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131585_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131585_aux

theorem PEqualNP.Outside.L_meta_131585 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8970308786285768704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131585_aux.witness (by decide +kernel)
