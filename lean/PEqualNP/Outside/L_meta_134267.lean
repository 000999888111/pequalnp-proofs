import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134267_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [12, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134267_aux

theorem PEqualNP.Outside.L_meta_134267 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16915707668494155938 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134267_aux.witness (by decide +kernel)
