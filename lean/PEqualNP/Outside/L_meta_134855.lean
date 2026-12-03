import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134855_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134855_aux

theorem PEqualNP.Outside.L_meta_134855 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19215357524772872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134855_aux.witness (by decide +kernel)
