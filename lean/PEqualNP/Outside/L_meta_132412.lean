import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132412_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 6]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132412_aux

theorem PEqualNP.Outside.L_meta_132412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15914947331833716974 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132412_aux.witness (by decide +kernel)
