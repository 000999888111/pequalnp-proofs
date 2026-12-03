import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133990_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133990_aux

theorem PEqualNP.Outside.L_meta_133990 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14253705900249281788 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133990_aux.witness (by decide +kernel)
