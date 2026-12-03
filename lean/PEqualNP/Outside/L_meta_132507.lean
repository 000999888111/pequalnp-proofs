import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132507_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132507_aux

theorem PEqualNP.Outside.L_meta_132507 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608630465711034304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132507_aux.witness (by decide +kernel)
