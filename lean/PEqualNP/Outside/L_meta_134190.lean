import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134190_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134190_aux

theorem PEqualNP.Outside.L_meta_134190 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6182416205526039290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134190_aux.witness (by decide +kernel)
