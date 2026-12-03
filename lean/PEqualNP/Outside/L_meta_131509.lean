import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131509_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131509_aux

theorem PEqualNP.Outside.L_meta_131509 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4240949779304730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131509_aux.witness (by decide +kernel)
