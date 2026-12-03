import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133016_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133016_aux

theorem PEqualNP.Outside.L_meta_133016 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17447757667235442607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133016_aux.witness (by decide +kernel)
