import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131483_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131483_aux

theorem PEqualNP.Outside.L_meta_131483 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787251356213395520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131483_aux.witness (by decide +kernel)
