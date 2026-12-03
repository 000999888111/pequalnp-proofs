import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135061_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135061_aux

theorem PEqualNP.Outside.L_meta_135061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18206307930335062783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135061_aux.witness (by decide +kernel)
