import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134215_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134215_aux

theorem PEqualNP.Outside.L_meta_134215 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361939663792768295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134215_aux.witness (by decide +kernel)
