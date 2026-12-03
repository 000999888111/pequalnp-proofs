import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134393_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134393_aux

theorem PEqualNP.Outside.L_meta_134393 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13470453402993688644 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134393_aux.witness (by decide +kernel)
