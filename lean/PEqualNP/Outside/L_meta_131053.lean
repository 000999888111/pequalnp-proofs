import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131053_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [9, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131053_aux

theorem PEqualNP.Outside.L_meta_131053 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14704196706276203007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131053_aux.witness (by decide +kernel)
