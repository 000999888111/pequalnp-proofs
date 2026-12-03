import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133030_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [7, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133030_aux

theorem PEqualNP.Outside.L_meta_133030 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446674554308124901 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133030_aux.witness (by decide +kernel)
