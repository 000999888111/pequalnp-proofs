import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135589_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [16, 8]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135589_aux

theorem PEqualNP.Outside.L_meta_135589 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9862188945433234524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135589_aux.witness (by decide +kernel)
