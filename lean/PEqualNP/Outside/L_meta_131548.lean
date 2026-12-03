import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131548_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [7, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131548_aux

theorem PEqualNP.Outside.L_meta_131548 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433754245753973507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131548_aux.witness (by decide +kernel)
