import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134101_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [12, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134101_aux

theorem PEqualNP.Outside.L_meta_134101 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506654749630136234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134101_aux.witness (by decide +kernel)
