import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131449_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131449_aux

theorem PEqualNP.Outside.L_meta_131449 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288264569616346895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131449_aux.witness (by decide +kernel)
