import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131519_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131519_aux

theorem PEqualNP.Outside.L_meta_131519 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422799643661361911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131519_aux.witness (by decide +kernel)
