import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134639_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [3, 15]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134639_aux

theorem PEqualNP.Outside.L_meta_134639 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17155159940799618911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134639_aux.witness (by decide +kernel)
