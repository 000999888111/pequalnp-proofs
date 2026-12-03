import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134004_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134004_aux

theorem PEqualNP.Outside.L_meta_134004 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17277478353481303301 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134004_aux.witness (by decide +kernel)
