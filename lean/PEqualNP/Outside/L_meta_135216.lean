import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135216_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135216_aux

theorem PEqualNP.Outside.L_meta_135216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422799493848051213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135216_aux.witness (by decide +kernel)
