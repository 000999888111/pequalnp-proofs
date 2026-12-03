import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133158_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133158_aux

theorem PEqualNP.Outside.L_meta_133158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398871632446729725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133158_aux.witness (by decide +kernel)
