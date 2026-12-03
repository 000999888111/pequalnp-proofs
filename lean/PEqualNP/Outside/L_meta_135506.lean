import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135506_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135506_aux

theorem PEqualNP.Outside.L_meta_135506 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427882045518677 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135506_aux.witness (by decide +kernel)
