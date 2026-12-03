import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134009_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134009_aux

theorem PEqualNP.Outside.L_meta_134009 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14450292002162078467 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134009_aux.witness (by decide +kernel)
