import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132050_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132050_aux

theorem PEqualNP.Outside.L_meta_132050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14736023796775432625 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132050_aux.witness (by decide +kernel)
