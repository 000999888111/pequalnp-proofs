import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134634_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134634_aux

theorem PEqualNP.Outside.L_meta_134634 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10366629418542082560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134634_aux.witness (by decide +kernel)
