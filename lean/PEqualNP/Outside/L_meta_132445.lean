import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132445_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 6]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132445_aux

theorem PEqualNP.Outside.L_meta_132445 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746756987437776880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132445_aux.witness (by decide +kernel)
