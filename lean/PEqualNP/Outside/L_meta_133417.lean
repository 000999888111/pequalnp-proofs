import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133417_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133417_aux

theorem PEqualNP.Outside.L_meta_133417 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376772443407669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133417_aux.witness (by decide +kernel)
