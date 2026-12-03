import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133426_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [1, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133426_aux

theorem PEqualNP.Outside.L_meta_133426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18406966108103028262 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133426_aux.witness (by decide +kernel)
