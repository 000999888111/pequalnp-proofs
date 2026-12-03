import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133130_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133130_aux

theorem PEqualNP.Outside.L_meta_133130 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321846745091865852 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133130_aux.witness (by decide +kernel)
