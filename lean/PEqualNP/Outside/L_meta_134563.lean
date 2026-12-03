import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134563_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134563_aux

theorem PEqualNP.Outside.L_meta_134563 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442503132519984871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134563_aux.witness (by decide +kernel)
