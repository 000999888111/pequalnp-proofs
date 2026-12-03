import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135232_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135232_aux

theorem PEqualNP.Outside.L_meta_135232 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442443816562595920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135232_aux.witness (by decide +kernel)
