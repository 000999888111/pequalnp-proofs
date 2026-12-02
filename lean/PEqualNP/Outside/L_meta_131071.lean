import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131071_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131071_aux

theorem PEqualNP.Outside.L_meta_131071 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47946387848910588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131071_aux.witness (by decide +kernel)
