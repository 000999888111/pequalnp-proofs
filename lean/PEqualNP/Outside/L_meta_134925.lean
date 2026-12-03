import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134925_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [7, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134925_aux

theorem PEqualNP.Outside.L_meta_134925 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373748219856226474 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134925_aux.witness (by decide +kernel)
