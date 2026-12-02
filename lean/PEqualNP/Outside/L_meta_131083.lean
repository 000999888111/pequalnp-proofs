import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131083_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131083_aux

theorem PEqualNP.Outside.L_meta_131083 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3380528489923490032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131083_aux.witness (by decide +kernel)
