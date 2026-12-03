import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135335_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135335_aux

theorem PEqualNP.Outside.L_meta_135335 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829767442183875077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135335_aux.witness (by decide +kernel)
