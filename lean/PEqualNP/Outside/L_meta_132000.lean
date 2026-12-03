import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132000_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132000_aux

theorem PEqualNP.Outside.L_meta_132000 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433739999364107485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132000_aux.witness (by decide +kernel)
