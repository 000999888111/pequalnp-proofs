import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134358_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134358_aux

theorem PEqualNP.Outside.L_meta_134358 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3404227898220937164 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134358_aux.witness (by decide +kernel)
