import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131535_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [6, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131535_aux

theorem PEqualNP.Outside.L_meta_131535 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446736340359868535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131535_aux.witness (by decide +kernel)
