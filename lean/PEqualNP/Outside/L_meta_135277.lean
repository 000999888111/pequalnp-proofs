import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135277_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135277_aux

theorem PEqualNP.Outside.L_meta_135277 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302871929511484684 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135277_aux.witness (by decide +kernel)
