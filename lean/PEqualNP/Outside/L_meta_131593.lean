import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131593_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131593_aux

theorem PEqualNP.Outside.L_meta_131593 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17798506719304257423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131593_aux.witness (by decide +kernel)
