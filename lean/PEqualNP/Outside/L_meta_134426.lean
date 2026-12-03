import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134426_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_134426_aux

theorem PEqualNP.Outside.L_meta_134426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11565420537585091703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134426_aux.witness (by decide +kernel)
