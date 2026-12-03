import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134798_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134798_aux

theorem PEqualNP.Outside.L_meta_134798 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422762110205631965 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134798_aux.witness (by decide +kernel)
