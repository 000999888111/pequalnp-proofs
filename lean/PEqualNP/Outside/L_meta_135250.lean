import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135250_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135250_aux

theorem PEqualNP.Outside.L_meta_135250 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757245211101650780 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135250_aux.witness (by decide +kernel)
