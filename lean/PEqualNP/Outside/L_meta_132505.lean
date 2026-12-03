import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132505_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132505_aux

theorem PEqualNP.Outside.L_meta_132505 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5791418353616666624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132505_aux.witness (by decide +kernel)
