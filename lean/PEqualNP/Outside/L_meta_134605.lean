import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134605_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134605_aux

theorem PEqualNP.Outside.L_meta_134605 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927623640150438131 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134605_aux.witness (by decide +kernel)
