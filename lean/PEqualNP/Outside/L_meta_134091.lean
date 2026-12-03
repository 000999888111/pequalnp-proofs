import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134091_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134091_aux

theorem PEqualNP.Outside.L_meta_134091 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446461523559627525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134091_aux.witness (by decide +kernel)
