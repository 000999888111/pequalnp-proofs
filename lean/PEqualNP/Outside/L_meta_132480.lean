import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132480_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132480_aux

theorem PEqualNP.Outside.L_meta_132480 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (140159081083043566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132480_aux.witness (by decide +kernel)
