import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134056_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134056_aux

theorem PEqualNP.Outside.L_meta_134056 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17334914470068342015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134056_aux.witness (by decide +kernel)
