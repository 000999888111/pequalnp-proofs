import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134891_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134891_aux

theorem PEqualNP.Outside.L_meta_134891 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16205324674687565839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134891_aux.witness (by decide +kernel)
