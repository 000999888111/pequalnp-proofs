import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131669_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131669_aux

theorem PEqualNP.Outside.L_meta_131669 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15602808872534496767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131669_aux.witness (by decide +kernel)
