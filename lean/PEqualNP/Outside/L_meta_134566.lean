import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134566_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134566_aux

theorem PEqualNP.Outside.L_meta_134566 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5909376555221709472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134566_aux.witness (by decide +kernel)
