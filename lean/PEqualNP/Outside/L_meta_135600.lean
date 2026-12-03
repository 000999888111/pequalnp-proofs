import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135600_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [1, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_135600_aux

theorem PEqualNP.Outside.L_meta_135600 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (418048546701063408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135600_aux.witness (by decide +kernel)
