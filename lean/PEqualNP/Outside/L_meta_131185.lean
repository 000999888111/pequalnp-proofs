import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131185_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131185_aux

theorem PEqualNP.Outside.L_meta_131185 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927529800367714053 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131185_aux.witness (by decide +kernel)
