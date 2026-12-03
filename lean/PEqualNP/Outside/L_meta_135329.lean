import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135329_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [9, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135329_aux

theorem PEqualNP.Outside.L_meta_135329 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12341837491480232704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135329_aux.witness (by decide +kernel)
