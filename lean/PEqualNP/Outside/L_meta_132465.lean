import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132465_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132465_aux

theorem PEqualNP.Outside.L_meta_132465 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13326354639226209541 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132465_aux.witness (by decide +kernel)
